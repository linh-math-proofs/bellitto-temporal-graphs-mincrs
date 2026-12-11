# Review guide: Every Instance of MinCRS Admits a Simple Optimal Solution (Bellitto et al. 2026)

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2604.27227](https://arxiv.org/abs/2604.27227)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 244 | `e25d1fb05a3a752a76c07c55c66891eca0e8cf0a119d0d0839e0417d600bef0b` |
| [`Defs.lean`](Defs.lean) | 118 | `74806b72efb4e7472af1b73d8d87eb2f177e52bf942a08ba82ab52dfab157342` |
| [`comparator.json`](comparator.json) | 15 | `0897180d20757e911acfad3f0e3a00a2ff56a3b94e5bf91e21e80ded0258d915` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `BBCEM2604.main_target`
- **Exported answer/definition(s):** `BBCEM2604.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace BBCEM2604

/-- A temporal edge on the vertex set `Fin n` (`arXiv:2604.27227v1`, Definition 1, p. 5): a pair
`({u, v}, t)` of an unordered pair of endpoints and an appearance time. -/
abbrev TemporalEdge (n : ℕ) : Type := Sym2 (Fin n) × ℕ

/-- Temporal graph (Definition 1, p. 5): a finite set of distinct temporal edges `({u, v}, t)` where
`u, v` are distinct vertices and `t ∈ ℕ*`. The vertex set is `Fin n`; the set of temporal edges is
`G`, and the number of temporal edges is `G.card`. -/
def IsTemporalGraph {n : ℕ} (G : Finset (TemporalEdge n)) : Prop :=
  ∀ e ∈ G, ¬ e.1.IsDiag ∧ 0 < e.2

/-- Simple temporal graph (p. 5): "for any pair `{u, v}` there is at most one temporal edge with
endpoints `u` and `v`", i.e. no edge between the same two vertices appears at two different times. -/
def IsSimple {n : ℕ} (G : Finset (TemporalEdge n)) : Prop :=
  ∀ e ∈ G, ∀ e' ∈ G, e.1 = e'.1 → e = e'

/-- One further step of a journey. `a = (x, t)` means: the journey is at vertex `x` and its last
temporal edge had appearance time `t`. The step uses the temporal edge `({x, y}, t')` with `t < t'`
and leads to `b = (y, t')`. -/
def JourneyStep {n : ℕ} (G : Finset (TemporalEdge n)) (a b : Fin n × ℕ) : Prop :=
  a.2 < b.2 ∧ (s(a.1, b.1), b.2) ∈ G

/-- Journeys (Definition 2, pp. 5-6): a sequence `(u_0, u_1, t_0), …, (u_{k-1}, u_k, t_{k-1})` with
every `({u_i, u_{i+1}}, t_i)` a temporal edge and `t_i < t_{i+1}` (strict journeys).
`Journey G u v t` says: there is a journey with at least one temporal edge from `u` to `v` whose
last temporal edge has appearance time `t`. It consists of a first temporal edge `({u, w}, t₀)`
followed by zero or more further steps (`sanity_journey_single`, `sanity_journey_snoc` and
`sanity_journey_induction` show that this is the inductive reading of Definition 2). -/
def Journey {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) (t : ℕ) : Prop :=
  ∃ (w : Fin n) (t₀ : ℕ),
    (s(u, w), t₀) ∈ G ∧ Relation.ReflTransGen (JourneyStep G) (w, t₀) (v, t)

/-- Reachability (Definition 3, p. 6): `v` is reachable from `u` if there is a journey from `u` to
`v`. For `u ≠ v` this is the arc `(u, v)` of the reachability graph `Reach(G)`. -/
def Reaches {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) : Prop :=
  ∃ t : ℕ, Journey G u v t

/-- `G` satisfies the request graph `R` (problem CRS, p. 6): for every arc `(u, v)` of the digraph
`R` there is a journey from `u` to `v` in `G`. `R u v` means that `(u, v)` is an arc. Digraphs have
no loops, so only pairs `u ≠ v` are requests (see `sanity_closed_journey_needs_repeat`). -/
def Satisfies {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, u ≠ v → R u v → Reaches G u v

/-- A solution of CRS / MinCRS on the request graph `R` (pp. 6-7): a temporal graph on the same
vertex set whose reachability graph contains all arcs of `R`. Its cost is `G.card`. -/
def IsSolution {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  IsTemporalGraph G ∧ Satisfies G R

/-- An optimal solution of MinCRS on `R` (p. 7): a solution with the minimum number of temporal
edges among all solutions. -/
def IsOptimalSolution {n : ℕ} (G : Finset (TemporalEdge n)) (R : Fin n → Fin n → Prop) : Prop :=
  IsSolution G R ∧ ∀ H : Finset (TemporalEdge n), IsSolution H R → G.card ≤ H.card

/-- The conjecture of Bellitto, Bouton Popper, Cauvi, Escoffier and Maistre-Matus (Section 5, last
item, p. 24): "every instance of MinCRS admits a simple optimal solution i.e. an optimal solution
where an edge between the same two vertices cannot appear at several different times". An instance
is a request graph `R` on `n` vertices. -/
def SimpleOptimalSolutionConjecture : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop),
    ∃ G : Finset (TemporalEdge n), IsOptimalSolution G R ∧ IsSimple G

/-- Equivalent form 1 (`sanity_iff_simple_replacement`): every solution can be replaced by a simple
solution with at most as many temporal edges. It is not the target itself. -/
def SimpleReplacementForm : Prop :=
  ∀ (n : ℕ) (R : Fin n → Fin n → Prop) (G : Finset (TemporalEdge n)), IsSolution G R →
    ∃ G' : Finset (TemporalEdge n), IsSolution G' R ∧ IsSimple G' ∧ G'.card ≤ G.card

/-- Equivalent form 2, without request graphs (`sanity_iff_reach_domination`; take
`R = Reach(G)`): every temporal graph is dominated, in reachability, by a simple temporal graph with
at most as many temporal edges. It is not the target itself. -/
def ReachDominationForm : Prop :=
  ∀ (n : ℕ) (G : Finset (TemporalEdge n)), IsTemporalGraph G →
    ∃ G' : Finset (TemporalEdge n),
      IsTemporalGraph G' ∧ IsSimple G' ∧ G'.card ≤ G.card ∧
      ∀ u v : Fin n, u ≠ v → Reaches G u v → Reaches G' u v

/-- Two temporal edges `{0, 1}` and `{1, 2}` with the same appearance time `1`. -/
def strictG : Finset (TemporalEdge 3) := {(s(0, 1), 1), (s(1, 2), 1)}

/-- The edge `{0, 1}` at times `1` and `2` on two vertices: the smallest non-simple temporal graph. -/
def doubleEdge : Finset (TemporalEdge 2) := {(s(0, 1), 1), (s(0, 1), 2)}

/-- Request graph `R` of Example 4 (Figure 2, left, p. 7), with `a, b, c, d, e = 0, 1, 2, 3, 4`.
Its ten arcs are `(c,d), (d,c), (d,e), (a,d), (c,a), (e,a), (b,a), (a,b), (b,c), (c,b)`. -/
def ex4R (u v : Fin 5) : Prop :=
  (u.val, v.val) ∈
    [(2, 3), (3, 2), (3, 4), (0, 3), (2, 0), (4, 0), (1, 0), (0, 1), (1, 2), (2, 1)]

/-- The solution `G` of Example 4 (Figure 2, centre, p. 7): the 5-cycle `a b c d e` with appearance
times `ab : 2`, `bc : 1`, `cd : 5`, `de : 4`, `ea : 3`. -/
def ex4G : Finset (TemporalEdge 5) :=
  {(s(0, 1), 2), (s(1, 2), 1), (s(2, 3), 5), (s(3, 4), 4), (s(4, 0), 3)}

/-- The classical gossip scheme on four vertices with `2n - 4 = 4` temporal edges (the bound of
Figure 1 and refs. [5, 19], p. 2): calls `01` and `23` at time `1`, calls `02` and `13` at time `2`. -/
def gossip4 : Finset (TemporalEdge 4) :=
  {(s(0, 1), 1), (s(2, 3), 1), (s(0, 2), 2), (s(1, 3), 2)}

/-- A non-simple temporal graph on the path `0 - 1 - 2`: edge `{0, 1}` at time `2`, and edge
`{1, 2}` at times `1` and `3`. -/
def pathMulti : Finset (TemporalEdge 3) := {(s(0, 1), 2), (s(1, 2), 1), (s(1, 2), 3)}

/-- A simple temporal graph on the triangle with three temporal edges. -/
def triangle3 : Finset (TemporalEdge 3) := {(s(0, 1), 1), (s(1, 2), 2), (s(0, 2), 3)}


/-- Sanity anchor J1 (Definition 2, one temporal edge): a temporal edge `({u, v}, t)` is a journey
from `u` to `v` with last time `t`. -/
theorem sanity_journey_single {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) (t : ℕ)
    (h : (s(u, v), t) ∈ G) : Journey G u v t := by
  sorry

/-- Sanity anchor J2 (Definition 2, one more edge): a journey from `u` to `v` with last time `t`
followed by a temporal edge `({v, w}, t')` with `t < t'` is a journey from `u` to `w`. -/
theorem sanity_journey_snoc {n : ℕ} (G : Finset (TemporalEdge n)) (u v w : Fin n) (t t' : ℕ)
    (j : Journey G u v t) (hlt : t < t') (h : (s(v, w), t') ∈ G) : Journey G u w t' := by
  sorry

/-- Sanity anchor J3 (Definition 2, nothing else is a journey): induction over journeys. With J1
and J2 this says that `Journey G u` is exactly the set of sequences of temporal edges that start
at `u`, are consecutive, and have strictly increasing appearance times. -/
theorem sanity_journey_induction {n : ℕ} (G : Finset (TemporalEdge n)) (u : Fin n)
    (motive : Fin n → ℕ → Prop)
    (single : ∀ (v : Fin n) (t : ℕ), (s(u, v), t) ∈ G → motive v t)
    (snoc : ∀ (v w : Fin n) (t t' : ℕ), Journey G u v t → motive v t → t < t' →
      (s(v, w), t') ∈ G → motive w t')
    (v : Fin n) (t : ℕ) (j : Journey G u v t) : motive v t := by
  sorry

/-- Sanity anchor 1 (side conditions of Definition 1): a loop `({0, 0}, 1)` and an edge at time `0`
are not temporal edges; `({0, 1}, 1)` is. -/
theorem sanity_definition_1_side_conditions :
    ¬ IsTemporalGraph ({(s(0, 0), 1)} : Finset (TemporalEdge 2)) ∧
    ¬ IsTemporalGraph ({(s(0, 1), 0)} : Finset (TemporalEdge 2)) ∧
    IsTemporalGraph ({(s(0, 1), 1)} : Finset (TemporalEdge 2)) := by
  sorry

/-- Sanity anchor 2 (no edges, no journeys): in the empty temporal graph nothing is reachable. So a
request graph with at least one arc needs at least one temporal edge. -/
theorem sanity_no_edges {n : ℕ} (u v : Fin n) :
    ¬ Reaches (∅ : Finset (TemporalEdge n)) u v := by
  sorry

/-- Sanity anchor 3 (edges are undirected; Section 4, p. 11: "paths of length one, i.e., temporal
edges, can now be used both ways"): one temporal edge `({u, v}, t)` gives a journey from `u` to `v`
and one from `v` to `u`. -/
theorem sanity_edge_both_directions {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) (t : ℕ)
    (h : (s(u, v), t) ∈ G) : Reaches G u v ∧ Reaches G v u := by
  sorry

/-- Sanity anchor 4 (monotonicity): adding temporal edges never destroys a journey. -/
theorem sanity_reaches_mono {n : ℕ} (G H : Finset (TemporalEdge n)) (h : G ⊆ H) (u v : Fin n) :
    Reaches G u v → Reaches H u v := by
  sorry

/-- Sanity anchor 5 (journeys are strict, p. 6): with `{0, 1}` and `{1, 2}` both at time `1`, vertex
`1` is reachable from `0` and `2` from `1`, but `2` is not reachable from `0`. -/
theorem sanity_strict_journeys :
    Reaches strictG 0 1 ∧ Reaches strictG 1 2 ∧ ¬ Reaches strictG 0 2 := by
  sorry

/-- Sanity anchor 6 (why requests are pairs `u ≠ v`): the non-simple graph `doubleEdge` has a closed
journey `0 → 1 → 0`, but no simple temporal graph on two vertices has a journey from `0` to `0`. If
loops `(u, u)` counted as requests, the conjecture would be false for a trivial reason. -/
theorem sanity_closed_journey_needs_repeat :
    IsTemporalGraph doubleEdge ∧ Journey doubleEdge 0 0 2 ∧
    ∀ G : Finset (TemporalEdge 2), IsTemporalGraph G → IsSimple G →
      ∀ t : ℕ, ¬ Journey G 0 0 t := by
  sorry

/-- Sanity anchor 7 (source Example 4 and Figure 2, p. 7): the printed `G` is a solution for the
request graph `R`, it is simple, it has 5 temporal edges, and, as printed, "the reachability graph
of `G` contains all arcs but `(d, a)`, `(d, b)` and `(e, b)`". -/
theorem sanity_example_4 :
    IsSolution ex4G ex4R ∧ IsSimple ex4G ∧ ex4G.card = 5 ∧
    ∀ u v : Fin 5, u ≠ v →
      (Reaches ex4G u v ↔ ¬ ((u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 1))) := by
  sorry

/-- Sanity anchor 8 (gossip problem for `n = 4`, p. 2): the scheme `gossip4` is a simple temporal
graph with `2n - 4 = 4` temporal edges in which every vertex reaches every other vertex. -/
theorem sanity_gossip_four :
    IsTemporalGraph gossip4 ∧ IsSimple gossip4 ∧ gossip4.card = 4 ∧
    ∀ u v : Fin 4, u ≠ v → Reaches gossip4 u v := by
  sorry

/-- Sanity anchor 9 (the known boundary `2n - 4`, here for `n = 4`): on four vertices every solution
with at least `4` temporal edges can be replaced by a simple solution that is not larger. -/
theorem sanity_boundary_four_vertices (R : Fin 4 → Fin 4 → Prop) (G : Finset (TemporalEdge 4))
    (h : 4 ≤ G.card) :
    ∃ G' : Finset (TemporalEdge 4), IsSolution G' R ∧ IsSimple G' ∧ G'.card ≤ G.card := by
  sorry

/-- Sanity anchor 10 (a repeated edge matched by a simple graph): `pathMulti` is not simple, has 3
temporal edges and connects all pairs of its 3 vertices; the simple graph `triangle3` does the same
with 3 temporal edges. -/
theorem sanity_repeated_edge_path :
    (IsTemporalGraph pathMulti ∧ ¬ IsSimple pathMulti ∧ pathMulti.card = 3 ∧
      ∀ u v : Fin 3, u ≠ v → Reaches pathMulti u v) ∧
    (IsTemporalGraph triangle3 ∧ IsSimple triangle3 ∧ triangle3.card = 3 ∧
      ∀ u v : Fin 3, u ≠ v → Reaches triangle3 u v) := by
  sorry

/-- Sanity anchor 11 (MinCRS is well defined): every request graph has a simple solution, and it has
an optimal solution. So "optimal solution" never refers to a minimum over the empty set. -/
theorem sanity_solutions_exist (n : ℕ) (R : Fin n → Fin n → Prop) :
    (∃ G : Finset (TemporalEdge n), IsSolution G R ∧ IsSimple G) ∧
    (∃ G : Finset (TemporalEdge n), IsOptimalSolution G R) := by
  sorry

/-- Sanity anchor 12 (replacement form): the target is equivalent to `SimpleReplacementForm`. -/
theorem sanity_iff_simple_replacement :
    SimpleOptimalSolutionConjecture ↔ SimpleReplacementForm := by
  sorry

/-- Sanity anchor 13 (request-free form): the target is equivalent to `ReachDominationForm`. -/
theorem sanity_iff_reach_domination :
    SimpleOptimalSolutionConjecture ↔ ReachDominationForm := by
  sorry

/-- Open truth value of `SimpleOptimalSolutionConjecture`: `true` if every instance of MinCRS has a
simple optimal solution; `false` if some request graph `R` has no optimal solution that is simple
(every simple solution has more temporal edges than some other solution). -/
def answer : Bool := sorry

/-- Main target: settle the conjecture of Bellitto, Bouton Popper, Cauvi, Escoffier and
Maistre-Matus (`arXiv:2604.27227v1`, Section 5, p. 24) either way, according to `answer`. -/
theorem main_target :
    if answer then SimpleOptimalSolutionConjecture else ¬ SimpleOptimalSolutionConjecture := by
  sorry

end BBCEM2604

end
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 proof over Mathlib alone (axioms propext, Classical.choice, Quot.sound) settling BBCEM2604.main_target with BBCEM2604.answer = true.
- **Statement divergences from source paper:** None; formalizes temporal graphs, strict journeys, and MinCRS directly following Section 2 and Section 5 of arXiv:2604.27227.

## 3. Proof architecture and module map

Total Lean source: **6 modules** (**1,485 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`CallBase.lean`](CallBase.lean) | 129 | `ValidCalls` (L11), `callStep` (L15), `foldCalls` (L20), `validCalls_nil` (L23), `validCalls_append` (L27), `validCalls_take` (L33), +12 more |
| [`CallSimplify.lean`](CallSimplify.lean) | 748 | Elementary `List` combinatorics — `call_list_simplify` (L455) |
| [`Challenge.lean`](Challenge.lean) | 244 | `TemporalEdge` (L14), `IsTemporalGraph` (L19), `IsSimple` (L24), `JourneyStep` (L30), `Journey` (L39), `Reaches` (L45), +31 more |
| [`Defs.lean`](Defs.lean) | 118 | `TemporalEdge` (L14), `IsTemporalGraph` (L19), `IsSimple` (L24), `JourneyStep` (L30), `Journey` (L39), `Reaches` (L45), +13 more |
| [`GraphBridge.lean`](GraphBridge.lean) | 223 | `temporalGraph_to_calls` (L39), `simple_calls_to_temporalGraph` (L107), `conjecture_of_call_list_simplify` (L195) |
| [`Solution.lean`](Solution.lean) | 23 | `answer` (L13), `main_target` (L16) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_mincrs.py`](scripts/verify_mincrs.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms BBCEM2604.main_target'
```
