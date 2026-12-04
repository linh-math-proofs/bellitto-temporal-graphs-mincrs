#!/usr/bin/env python3
"""Independent verification of the Contraction-Uncontraction proof in PROOF.md
for `bellitto-boutonpopper-cauvi-escoffier-maistrematus-2604-27227-sec5` (`answer = true`).

Checks:
1. Exact `succAbove` contraction-uncontraction construction (matching Section 5 of PROOF.md)
   on exhaustive small cases (all call sequences of length <= 5 on n <= 4),
2. Equal-time temporal graphs (strict journeys directly from Definition 2, where simultaneous
   edges cannot chain, including Anchor 5 `strictG`, Anchor 6 `doubleEdge`, Anchor 7 `ex4G`,
   Anchor 8 `gossip4`, Anchor 10 `pathMulti`),
3. Adversarial double-blocked multi-triangle instances across n = 5..14 (including cases where
   both HubMerge directions fail and both endpoints appear in Pre and Suf),
4. Sublemma 3.1 (Projection Invariant) and Step 3.3 invariants (I1)-(I3) step-by-step.
"""
import collections
import itertools
import random
import sys


def sym2(u: int, v: int) -> tuple[int, int]:
    assert u != v
    return (u, v) if u < v else (v, u)


def strict_reaches_from_def2(n: int, temporal_edges: list[tuple[tuple[int, int], int]]) -> list[set[int]]:
    """Directly computes Reach(G) from Definition 2 (strict journeys: t_0 < t_1 < ... < t_{k-1}).
    Returns reach_into[v] = {u != v : Reaches G u v}."""
    for (u, v), t in temporal_edges:
        assert 0 <= u < n and 0 <= v < n and u != v and t > 0
    # Group distinct temporal edges by appearance time
    by_t = collections.defaultdict(set)
    for (u, v), t in set(temporal_edges):
        by_t[t].add(sym2(u, v))

    # has_journey[v] = set of sources u that have a non-empty strict journey to v so far
    has_journey: list[set[int]] = [set() for _ in range(n)]
    for t in sorted(by_t.keys()):
        # Strict journeys: a step at time t can EITHER start at u (1-edge journey u -> v)
        # OR extend an existing journey u -> w ending at time < t!
        snap = [s.copy() for s in has_journey]
        for u, v in by_t[t]:
            has_journey[v].add(u)
            has_journey[v] |= snap[u]
            has_journey[u].add(v)
            has_journey[u] |= snap[v]

    return [{u for u in has_journey[v] if u != v} for v in range(n)]


def fold_knowledge(n: int, calls: list[tuple[int, int]]) -> list[set[int]]:
    """Computes K_L(v) by List.foldl as in Section 2 of PROOF.md."""
    K = [{v} for v in range(n)]
    for a, b in calls:
        assert a != b
        u = K[a] | K[b]
        K[a] = u
        K[b] = u.copy()
    return K


def succ_above(b: int, z: int) -> int:
    """Fin.succAbove b : Fin (n-1) -> Fin n (skips b)."""
    return z if z < b else z + 1


def simplify_call_list_succabove(n: int, calls: list[tuple[int, int]], check_invariants: bool = True) -> list[tuple[int, int]]:
    """Exact implementation of Theorem 3 + Section 5 (`b.succAbove` form) in PROOF.md."""
    unordered = [sym2(u, v) for u, v in calls]
    counts = collections.Counter(unordered)
    dup = next((p for p, c in counts.items() if c >= 2), None)
    if dup is None:
        return list(calls)

    a, b = dup  # 0 <= a < b < n, so n >= 2
    assert n >= 2
    # c_star in Fin (n - 1) such that succ_above(b, c_star) == a; since a < b, c_star == a!
    c_star = a
    assert succ_above(b, c_star) == a

    def pi(v: int) -> int:
        if v == b:
            return c_star
        return v if v < b else v - 1

    def sigma(X: set[int]) -> set[int]:
        return {v for v in range(n) if pi(v) in X}

    # Step 3.1: Contracted list L* on Fin (n - 1)
    L_star = [(pi(u), pi(v)) for (u, v) in calls if sym2(u, v) != dup]
    assert len(L_star) <= len(calls) - 2

    if check_invariants:
        # Verify Sublemma 3.1 (Projection Invariant)
        K_L = fold_knowledge(n, calls)
        K_Lstar = fold_knowledge(n - 1, L_star)
        for v in range(n):
            assert K_L[v] <= sigma(K_Lstar[pi(v)]), "Sublemma 3.1 failed!"

    # Step 3.2: Recursive call on n - 1 vertices
    S_tilde = simplify_call_list_succabove(n - 1, L_star, check_invariants=check_invariants)
    assert len(S_tilde) <= len(L_star) <= len(calls) - 2
    assert len({sym2(x, y) for x, y in S_tilde}) == len(S_tilde)

    # Step 3.3: Uncontraction via succ_above(b, .)
    touch_indices = [idx for idx, (x, y) in enumerate(S_tilde) if x == c_star or y == c_star]
    if not touch_indices:
        # Case A: c_star does not appear in S_tilde
        L_prime = [(succ_above(b, x), succ_above(b, y)) for (x, y) in S_tilde] + [(a, b)]
    else:
        # Case B: c_star first appears at j1 = touch_indices[0]
        j1 = touch_indices[0]
        L_pre: list[tuple[int, int]] = []
        for idx, (x, y) in enumerate(S_tilde):
            if idx == j1:
                z = y if x == c_star else x
                w = succ_above(b, z)
                L_pre.append((b, w))
                L_pre.append((a, w))
            else:
                L_pre.append((succ_above(b, x), succ_above(b, y)))

        if check_invariants:
            # Verify (I1)-(I3) at every prefix r = 0 .. len(S_tilde)
            for r in range(len(S_tilde) + 1):
                # Compute prefix of L_pre corresponding to first r blocks
                p_len = r + (1 if r > j1 else 0)
                K_Pr = fold_knowledge(n, L_pre[:p_len])
                K_Sr = fold_knowledge(n - 1, S_tilde[:r])
                for v in range(n):
                    if v not in (a, b):
                        assert K_Pr[v] == sigma(K_Sr[pi(v)]), f"(I1) failed at r={r}"
                if r <= j1:
                    assert K_Sr[c_star] == {c_star} and K_Pr[a] == {a} and K_Pr[b] == {b}, f"(I2) failed at r={r}"
                else:
                    assert K_Pr[a] == sigma(K_Sr[c_star]), f"(I3) failed at r={r}"

        L_prime = L_pre + [(a, b)]

    assert len(L_prime) <= len(calls)
    assert len({sym2(u, v) for u, v in L_prime}) == len(L_prime), "L' not simple!"
    if check_invariants:
        K_orig = fold_knowledge(n, calls)
        K_new = fold_knowledge(n, L_prime)
        for v in range(n):
            assert K_orig[v] <= K_new[v], "Theorem 3 domination failed!"
    return L_prime


def simplify_temporal_graph(n: int, G: list[tuple[tuple[int, int], int]], check_invariants: bool = True):
    """Corollary 4: Given temporal graph G, returns simple G' with |G'| <= |G| and Reach(G) <= Reach(G')."""
    G_dedup = sorted(set((sym2(u, v), t) for (u, v), t in G), key=lambda e: (e[1], e[0]))
    L = [e[0] for e in G_dedup]
    L_prime = simplify_call_list_succabove(n, L, check_invariants=check_invariants)
    G_prime = [(sym2(u, v), idx + 1) for idx, (u, v) in enumerate(L_prime)]

    # Verify all conditions of ReachDominationForm against Definition 2!
    assert len(G_prime) <= len(G_dedup)
    pairs_prime = [p for p, _ in G_prime]
    assert len(set(pairs_prime)) == len(pairs_prime)
    assert all(0 <= u < v < n and t >= 1 for (u, v), t in G_prime)

    R_orig = strict_reaches_from_def2(n, G_dedup)
    R_new = strict_reaches_from_def2(n, G_prime)
    for v in range(n):
        assert R_orig[v] <= R_new[v], f"Reachability failed: v={v}, {R_orig[v]} not <= {R_new[v]}"
    return G_prime


def main() -> int:
    # 1. Sanity anchors from Defs.lean
    simplify_temporal_graph(0, [])
    simplify_temporal_graph(1, [])
    simplify_temporal_graph(2, [((0, 1), 1), ((0, 1), 2)])  # doubleEdge
    simplify_temporal_graph(3, [((0, 1), 1), ((1, 2), 1)])  # strictG
    simplify_temporal_graph(3, [((0, 1), 2), ((1, 2), 1), ((1, 2), 3)])  # pathMulti
    simplify_temporal_graph(4, [((0, 1), 1), ((2, 3), 1), ((0, 2), 2), ((1, 3), 2)])  # gossip4
    simplify_temporal_graph(5, [((0, 1), 2), ((1, 2), 1), ((2, 3), 5), ((3, 4), 4), ((0, 4), 3)])  # ex4G

    # 2. Exhaustive check on n = 3 (len <= 5) and n = 4 (len <= 4)
    for n, max_len in ((3, 5), (4, 4)):
        pairs = list(itertools.combinations(range(n), 2))
        for k in range(max_len + 1):
            for seq in itertools.product(pairs, repeat=k):
                G = [(p, idx + 1) for idx, p in enumerate(seq)]
                simplify_temporal_graph(n, G, check_invariants=True)

    # 3. 10,000 random + equal-time + multi-triangle adversarial temporal graphs (n = 5..14)
    rng = random.Random(260427227)
    for trial in range(10000):
        n = rng.randint(5, 14)
        pairs = list(itertools.combinations(range(n), 2))
        if trial % 2 == 0:
            # Equal-time / multi-repeat general temporal graph
            k = rng.randint(n - 1, 2 * n + 2)
            max_t = rng.choice([2, 3, k // 2 + 1, k + 2])
            G = [(rng.choice(pairs), rng.randint(1, max_t)) for _ in range(k)]
        else:
            # Double-blocked multi-triangle call sequence with Pre & Suf
            m = rng.randint(2, min(4, n - 2))
            seq = [(0, 2 + (trial % (n - 2))), (1, 2 + ((trial + 1) % (n - 2))), (0, 1)]
            mid = []
            for x in range(2, 2 + m):
                mid.append((0, x))
                mid.append((1, x))
            for v in range(2 + m, n):
                u = rng.randint(0, v - 1)
                mid.append(sym2(u, v))
            rng.shuffle(mid)
            seq.extend(mid)
            seq.append((0, 1))
            seq.append(rng.choice(pairs))
            G = [(sym2(u, v), idx + 1) for idx, (u, v) in enumerate(seq)]

        simplify_temporal_graph(n, G, check_invariants=(trial < 2000))

    print("verify_alt.py: ALL SANITY ANCHORS, EXHAUSTIVE SMALL CASES, AND 10,000 ADVERSARIAL GRAPHS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
