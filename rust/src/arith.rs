//! Arithmetic primitives for base-3 tree exploration (`mod 3^d`) and path buffers.

pub const EVEN: u8 = 0;
pub const ODD: u8 = 1;
pub const MAX_D: usize = 79; // 2 * 3^79 < 2^128
pub const MAX_SUBSET_D: usize = 39; // 2 * 3^39 < u64::MAX

#[inline]
pub fn stopping_const(p: i64, q: i64) -> f64 {
    (q as f64) / ((q as f64) * 2.0f64.ln() - (p as f64) * 3.0f64.ln())
}

pub fn build_pow3() -> [u128; MAX_D + 1] {
    let mut t = [1u128; MAX_D + 1];
    for i in 1..=MAX_D {
        t[i] = t[i - 1] * 3;
    }
    t
}

pub fn build_pow3_u64() -> [u64; MAX_SUBSET_D + 1] {
    let mut t = [1u64; MAX_SUBSET_D + 1];
    for i in 1..=MAX_SUBSET_D {
        t[i] = t[i - 1] * 3;
    }
    t
}

const INV3_U128: u128 = 0xAAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAB;

#[inline(always)]
pub fn mod3_u128(x: u128) -> u64 {
    let hi = (x >> 64) as u64;
    let lo = x as u64;
    let s = (hi % 3) + (lo % 3);
    if s >= 3 {
        s - 3
    } else {
        s
    }
}

#[inline(always)]
pub fn div3_exact_u128(x: u128) -> u128 {
    debug_assert_eq!(mod3_u128(x), 0);
    x.wrapping_mul(INV3_U128)
}

/// Fast exact modulo by `3^d` for `d in 1..=16` using multiply-shift (0 hardware divisions).
pub struct Pow3Mod {
    m: [u64; 17],
    mul: [u64; 17],
    shift: [u32; 17],
    pow2_64_mod: [u64; 17],
}

impl Pow3Mod {
    pub fn new(pow3: &[u64; MAX_SUBSET_D + 1]) -> Self {
        let mut m = [1u64; 17];
        let mut mul = [0u64; 17];
        let mut shift = [0u32; 17];
        let mut pow2_64_mod = [0u64; 17];
        for d in 1..=16 {
            let md = pow3[d];
            m[d] = md;
            let l = 63 - md.leading_zeros();
            let s = 64 + l;
            let q = (1u128 << s) / (md as u128);
            debug_assert!(q <= (u64::MAX as u128));
            mul[d] = q as u64;
            shift[d] = s;
            pow2_64_mod[d] = ((1u128 << 64) % (md as u128)) as u64;
        }
        Self {
            m,
            mul,
            shift,
            pow2_64_mod,
        }
    }

    #[inline(always)]
    pub fn modulus(&self, d: usize) -> u64 {
        self.m[d]
    }

    #[inline(always)]
    pub fn rem(&self, x: u64, d: usize) -> u64 {
        let m = self.m[d];
        let q_est = (((x as u128) * (self.mul[d] as u128)) >> self.shift[d]) as u64;
        let mut r = x - q_est * m;
        if r >= m {
            r -= m;
        }
        r
    }

    #[inline(always)]
    pub fn rem_u128(&self, x: u128, d: usize) -> u64 {
        let hi = (x >> 64) as u64;
        let lo = x as u64;
        if hi == 0 {
            return self.rem(lo, d);
        }
        let r_hi = self.rem(hi, d);
        let r_lo = self.rem(lo, d);
        self.rem(r_hi * self.pow2_64_mod[d] + r_lo, d)
    }
}

/// Fixed-capacity stack buffer storing a candidate leaf path of `EVEN`/`ODD` steps.
pub struct SmallPath {
    buf: [u8; 2048],
    len: usize,
}

impl SmallPath {
    #[inline]
    pub fn new() -> Self {
        Self {
            buf: [0u8; 2048],
            len: 0,
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    #[inline(always)]
    pub fn push(&mut self, v: u8) {
        debug_assert!(self.len < self.buf.len());
        self.buf[self.len] = v;
        self.len += 1;
    }

    #[inline(always)]
    pub fn push_evens(&mut self, count: usize) {
        let end = self.len + count;
        debug_assert!(end <= self.buf.len());
        self.buf[self.len..end].fill(EVEN);
        self.len = end;
    }

    #[inline(always)]
    pub fn truncate(&mut self, new_len: usize) {
        debug_assert!(new_len <= self.len);
        self.len = new_len;
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

impl Default for SmallPath {
    fn default() -> Self {
        Self::new()
    }
}

/// Deterministic 64-bit FNV-1a hasher for checkpoint integrity checks.
pub struct Fnv64 {
    state: u64,
}

impl Fnv64 {
    pub fn new() -> Self {
        Self {
            state: 0xcbf2_9ce4_8422_2325,
        }
    }

    #[inline]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.state ^= b as u64;
            self.state = self.state.wrapping_mul(0x0100_0000_01b3);
        }
    }

    #[inline]
    pub fn write_u64(&mut self, v: u64) {
        self.write_bytes(&v.to_le_bytes());
    }

    #[inline]
    pub fn write_i64(&mut self, v: i64) {
        self.write_bytes(&v.to_le_bytes());
    }

    #[inline]
    pub fn finish(&self) -> u64 {
        self.state
    }
}

impl Default for Fnv64 {
    fn default() -> Self {
        Self::new()
    }
}
