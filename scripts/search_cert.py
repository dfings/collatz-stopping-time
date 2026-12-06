#!/usr/bin/env python3
"""Search and emit Applegate-Lagarias pruned-tree certificates for Collatz stopping times.

Matches the exact Lean 4 semantics of `simPath`, `checkLeaf`, `checkTree`, and `CertPair`
in `CollatzStoppingTime/Certificate.lean`.
"""

from __future__ import annotations

import argparse
import math
import time
from collections import deque
from dataclasses import dataclass
from typing import Optional

EVEN = 0
ODD = 1


@dataclass
class Leaf:
    path: tuple[int, ...]


@dataclass
class Split:
    c0: Node
    c1: Node
    c2: Node


Node = Leaf | Split


def sim_path(r: int, d: int, path: tuple[int, ...]) -> bool:
    for step in path:
        if step == EVEN:
            if d == 0:
                return False
            r = (2 * r) % (3**d)
        else:
            if d < 2 or r % 3 != 2:
                return False
            r_next = ((2 * r - 1) // 3) % (3 ** (d - 1))
            if r_next % 3 == 0:
                return False
            r = r_next
            d -= 1
    return True


def check_leaf(p: int, q: int, r: int, d: int, path: tuple[int, ...]) -> bool:
    k = len(path)
    e = sum(path)
    return (
        k >= 1
        and p * k <= q * e
        and (16**e) < (5**e) * (2**k)
        and sim_path(r, d, path)
    )


def check_tree(p: int, q: int, r: int, d: int, node: Node) -> bool:
    if isinstance(node, Leaf):
        return check_leaf(p, q, r, d, node.path)
    step = 3**d
    return (
        check_tree(p, q, r, d + 1, node.c0)
        and check_tree(p, q, r + step, d + 1, node.c1)
        and check_tree(p, q, r + 2 * step, d + 1, node.c2)
    )


def find_leaf_for_residue(
    p: int, q: int, r: int, d: int, max_k_cap: int = 40
) -> Optional[tuple[int, ...]]:
    """BFS for the shortest valid backward path from `(r, d)` achieving ratio >= p/q."""
    if d < 2:
        return None
    max_e_possible = d - 1
    k_limit = min(max_k_cap, (q * max_e_possible) // p)
    if k_limit < 1:
        return None

    pow3 = [3**i for i in range(d + 1)]
    # Precompute minimal extra even steps m >= 0 needed for 16^e < 5^e * 2^(k + m),
    # and check if m fits within (q * e) // p - k.
    # Queue stores (cur_r, cur_d, k, e, path)
    queue: deque[tuple[int, int, int, int, tuple[int, ...]]] = deque()
    queue.append((r, d, 0, 0, ()))
    visited: set[tuple[int, int, int]] = {(r, d, 0)}

    while queue:
        cur_r, cur_d, k, e, path = queue.popleft()
        if k >= 1 and p * k <= q * e:
            # Test immediate validity or padding with EVEN steps
            max_m = (q * e) // p - k
            lhs = 16**e
            rhs = (5**e) * (2**k)
            if lhs < rhs:
                return path
            for m in range(1, max_m + 1):
                rhs *= 2
                if lhs < rhs:
                    return path + (EVEN,) * m

        if k >= k_limit:
            continue

        # Every future ODD step takes 1 step and consumes 1 from (cur_d - 1),
        # and every step increases k by >= 1, so for any valid completion:
        # p * k - q * e <= (q - p) * (cur_d - 1).
        budget = (q - p) * (cur_d - 1) + q * e

        # Branch 1: ODD step (try ODD first to favor shorter high-ratio paths)
        # On ODD, (q-p)*(cur_d-2) + q*(e+1) - p*(k+1) == (q-p)*(cur_d-1) + q*e - p*k.
        if cur_d >= 2 and cur_r % 3 == 2 and p * k <= budget:
            next_d = cur_d - 1
            next_r = ((2 * cur_r - 1) // 3) % pow3[next_d]
            if next_r % 3 != 0:
                state = (next_r, next_d, e + 1)
                if state not in visited:
                    visited.add(state)
                    queue.append((next_r, next_d, k + 1, e + 1, path + (ODD,)))

        # Branch 2: EVEN step (only if ratio budget allows it and we can still reach e >= 1)
        if (cur_d >= 2 or e >= 1) and p * (k + 1) <= budget:
            next_r = (2 * cur_r) % pow3[cur_d]
            state = (next_r, cur_d, e)
            if state not in visited:
                visited.add(state)
                queue.append((next_r, cur_d, k + 1, e, path + (EVEN,)))

    return None


def build_tree(
    p: int, q: int, r: int, d: int, max_d: int, max_k_cap: int = 40
) -> Node:
    path = find_leaf_for_residue(p, q, r, d, max_k_cap=max_k_cap)
    if path is not None:
        return Leaf(path)
    if d >= max_d:
        raise RuntimeError(
            f"Exceeded max_d={max_d} at residue r={r} (mod 3^{d}) for ratio {p}/{q}"
        )
    step = 3**d
    return Split(
        build_tree(p, q, r, d + 1, max_d, max_k_cap=max_k_cap),
        build_tree(p, q, r + step, d + 1, max_d, max_k_cap=max_k_cap),
        build_tree(p, q, r + 2 * step, d + 1, max_d, max_k_cap=max_k_cap),
    )


def search_pair(
    p: int, q: int, max_d: int = 24, max_k_cap: int = 40
) -> tuple[Node, Node]:
    t1 = build_tree(p, q, 1, 1, max_d, max_k_cap=max_k_cap)
    t2 = build_tree(p, q, 2, 1, max_d, max_k_cap=max_k_cap)
    assert check_tree(p, q, 1, 1, t1)
    assert check_tree(p, q, 2, 1, t2)
    return t1, t2


def tree_stats(node: Node, d: int = 1) -> tuple[int, int, int]:
    """Return (leaf_count, max_d, max_k)."""
    if isinstance(node, Leaf):
        return (1, d, len(node.path))
    l0, d0, k0 = tree_stats(node.c0, d + 1)
    l1, d1, k1 = tree_stats(node.c1, d + 1)
    l2, d2, k2 = tree_stats(node.c2, d + 1)
    return (l0 + l1 + l2, max(d0, d1, d2), max(k0, k1, k2))


def format_path_lean(path: tuple[int, ...]) -> str:
    elems = ", ".join(".even" if s == EVEN else ".odd" for s in path)
    return f"[{elems}]"


def format_tree_lean(node: Node, indent: int = 2) -> str:
    pad = " " * indent
    if isinstance(node, Leaf):
        return f"{pad}(.leaf {format_path_lean(node.path)})"
    c0 = format_tree_lean(node.c0, indent + 2)
    c1 = format_tree_lean(node.c1, indent + 2)
    c2 = format_tree_lean(node.c2, indent + 2)
    return f"{pad}(.split\n{c0}\n{c1}\n{c2})"


def emit_lean(name: str, p: int, q: int, t1: Node, t2: Node) -> str:
    return (
        f"def {name} : CertPair {p} {q} where\n"
        f"  t1 :=\n{format_tree_lean(t1, 4)}\n"
        f"  t2 :=\n{format_tree_lean(t2, 4)}\n"
        f"  valid1 := by decide\n"
        f"  valid2 := by decide\n"
    )


def stopping_constant(p: int, q: int) -> float:
    return q / (q * math.log(2) - p * math.log(3))


def main() -> None:
    parser = argparse.ArgumentParser(description="Search Applegate-Lagarias certificates")
    parser.add_argument("--p", type=int, help="Numerator of ones-ratio")
    parser.add_argument("--q", type=int, help="Denominator of ones-ratio")
    parser.add_argument("--max-d", type=int, default=24, help="Max 3-adic precision d")
    parser.add_argument("--max-k", type=int, default=40, help="Max path length k per leaf")
    parser.add_argument("--emit-lean", type=str, help="Emit Lean CertPair with this name")
    args = parser.parse_args()

    if args.p is not None and args.q is not None:
        t0 = time.perf_counter()
        t1, t2 = search_pair(args.p, args.q, max_d=args.max_d, max_k_cap=args.max_k)
        dt = time.perf_counter() - t0
        l1, d1, k1 = tree_stats(t1)
        l2, d2, k2 = tree_stats(t2)
        c = stopping_constant(args.p, args.q)
        print(
            f"# p/q={args.p}/{args.q}, c={c:.5f}, leaves={l1+l2}, "
            f"max_d={max(d1, d2)}, max_k={max(k1, k2)}, time={dt:.4f}s"
        )
        if args.emit_lean:
            print(emit_lean(args.emit_lean, args.p, args.q, t1, t2))
        return

    ratios = [(1, 4), (1, 3), (2, 5), (3, 7), (4, 9), (5, 11)]
    print(f"{'p/q':<8} {'c (ln n)':>10} {'leaves':>10} {'max_d':>7} {'max_k':>7} {'time (s)':>10}")
    print("-" * 58)
    for p, q in ratios:
        t0 = time.perf_counter()
        try:
            t1, t2 = search_pair(p, q, max_d=args.max_d, max_k_cap=args.max_k)
            dt = time.perf_counter() - t0
            l1, d1, k1 = tree_stats(t1)
            l2, d2, k2 = tree_stats(t2)
            c = stopping_constant(p, q)
            print(
                f"{f'{p}/{q}':<8} {c:10.5f} {l1+l2:10d} {max(d1,d2):7d} {max(k1,k2):7d} {dt:10.4f}"
            )
        except RuntimeError as exc:
            dt = time.perf_counter() - t0
            print(f"{f'{p}/{q}':<8} FAILED ({exc}) in {dt:.4f}s")


if __name__ == "__main__":
    main()
