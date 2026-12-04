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

end BBCEM2604

end
