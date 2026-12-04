# Every Instance of Minimum Connectivity Requirement Satisfiability Admits a Simple Optimal Solution

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We prove the Section 5 conjecture of Bellitto, Bouton Popper, Cauvi, Escoffier, and Maistre-Matus (SAND 2026, `arXiv:2604.27227`): every instance of Minimum Connectivity Requirement Satisfiability (`MinCRS`) on a loopless request digraph $R = (V, A)$ admits a *simple* optimal temporal graph (at most one time label per unordered vertex pair). Ordering temporal edges non-decreasingly in time reduces strict reachability to ordered edge lists; whenever an edge $\{a, b\}$ appears at least twice, contracting $a, b \mapsto c^*$ onto $n - 1$ vertices yields a simple list of length $\le m - 2$, and expanding the first edge incident to $c^*$ into two consecutive edges while appending $\{a, b\}$ at the end restores full reachability on $V$ at cost $+2$ without repeating any edge.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
lake env leanchecker
python3 scripts/verify_mincrs.py
```

All Lean modules compile with zero `sorry`s outside the challenge statement placeholder in `Challenge.lean` and depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
