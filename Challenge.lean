module

public import Mathlib

/-!
# Counterexamples to the strong stress-flex conjecture

Place a bar on every edge of a convex polytope and join every vertex to a cone point `o` by
a further bar. The strong stress-flex conjecture of Connelly, Gortler, Theran and Winter
(arXiv:2404.15590, Conjecture 5.2) predicts `∑ i, a i • v i = 0` wherever `o` lies, for all cone
weights `a` of an equilibrium stress and all velocities `v` of an infinitesimal flex.

These are Theorems 1.1(b), 1.3 and 1.4(a) of the paper hexagon:2612.10496v1. Its equations (1)
and (2) are `Flex` and `Stress` below. The four proofs are deliberately left open here and
supplied by `Solution`, which does not import this file.
-/

@[expose] public section

namespace ConedPolytope

variable {n d : ℕ}

/-- The points `p i` are the vertices of a convex polytope of full dimension `d`. They lie in no
common hyperplane, and each of them is the only maximum, among all `p l`, of some linear
functional. In particular they are distinct. -/
def IsPolytope (p : Fin n → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range p) = ⊤ ∧
    ∀ i, ∃ c : Fin d → ℝ, ∀ l, l ≠ i → c ⬝ᵥ p l < c ⬝ᵥ p i

/-- The edge graph of the polytope with vertices `p i`. Two distinct vertices are joined when
some linear functional attains its maximum over the vertices exactly at these two. -/
def edgeGraph (p : Fin n → Fin d → ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => ∃ c : Fin d → ℝ, c ⬝ᵥ p i = c ⬝ᵥ p j ∧
    ∀ l, l ≠ i → l ≠ j → c ⬝ᵥ p l < c ⬝ᵥ p i

/-- An infinitesimal flex of the framework with joints `p i` and graph `G`, coned from `o`. The
velocities `v i` preserve to first order the lengths of the bars from `o`, which is at rest, and
of the bars of `G`. -/
def Flex (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) (o : Fin d → ℝ)
    (v : Fin n → Fin d → ℝ) : Prop :=
  (∀ i, (p i - o) ⬝ᵥ v i = 0) ∧ ∀ i j, G.Adj i j → (p j - p i) ⬝ᵥ (v j - v i) = 0

/-- An equilibrium stress of the same framework. The real weights `ω i j` on the bars of `G` and
`a i` on the bars from `o` balance at every joint. Weights may have either sign or vanish. -/
def Stress (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) (o : Fin d → ℝ)
    (ω : Fin n → Fin n → ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ i j, ω i j = ω j i) ∧ (∀ i j, ¬ G.Adj i j → ω i j = 0) ∧
    ∀ i, ∑ j, ω i j • (p j - p i) = a i • (p i - o)

/-- **Theorem 1.1(b).** In every dimension `d ≥ 4` the conjecture fails for a convex polytope
with `d + 4` vertices and a cone point in its interior. -/
theorem interior_counterexample (d : ℕ) (hd : 4 ≤ d) :
    ∃ (p : Fin (d + 4) → Fin d → ℝ) (o : Fin d → ℝ),
      IsPolytope p ∧ o ∈ interior (convexHull ℝ (Set.range p)) ∧
      ∃ ω a v, Stress (edgeGraph p) p o ω a ∧ Flex (edgeGraph p) p o v ∧
        ∑ i, a i • v i ≠ 0 := by
  sorry

/-- **Theorem 1.4(a), existence.** In every dimension `d ≥ 3` the conjecture fails for a convex
polytope with `d + 2` vertices and a cone point outside it. -/
theorem exterior_counterexample (d : ℕ) (hd : 3 ≤ d) :
    ∃ (p : Fin (d + 2) → Fin d → ℝ) (o : Fin d → ℝ),
      IsPolytope p ∧ o ∉ convexHull ℝ (Set.range p) ∧
      ∃ ω a v, Stress (edgeGraph p) p o ω a ∧ Flex (edgeGraph p) p o v ∧
        ∑ i, a i • v i ≠ 0 := by
  sorry

/-- **Theorem 1.4(a), minimality.** The conjecture holds for every `d`-polytope with fewer than
`d + 2` vertices, wherever the cone point lies. -/
theorem orthogonal_of_few_vertices (hn : n < d + 2) {p : Fin n → Fin d → ℝ} {o : Fin d → ℝ}
    {ω : Fin n → Fin n → ℝ} {a : Fin n → ℝ} {v : Fin n → Fin d → ℝ} (hp : IsPolytope p)
    (hω : Stress (edgeGraph p) p o ω a) (hv : Flex (edgeGraph p) p o v) :
    ∑ i, a i • v i = 0 := by
  sorry

/-- **Theorem 1.3.** For an arbitrary framework coned from `o`, a stress and a flex are
orthogonal if on every line through `o`, with direction `y`, one of the following holds. Either
`a` is a limit of cone weights of stresses for cone points on this line other than `o`, or `v` is
a limit of flexes for such cone points. -/
theorem orthogonal_of_limits {G : SimpleGraph (Fin n)} {p : Fin n → Fin d → ℝ} {o : Fin d → ℝ}
    {ω : Fin n → Fin n → ℝ} {a : Fin n → ℝ} {v : Fin n → Fin d → ℝ}
    (hω : Stress G p o ω a) (hv : Flex G p o v)
    (h : ∀ y : Fin d → ℝ, y ≠ 0 →
      a ∈ closure {b | ∃ r : ℝ, r ≠ 0 ∧ ∃ ω', Stress G p (o + r • y) ω' b} ∨
      v ∈ closure {u | ∃ r : ℝ, r ≠ 0 ∧ Flex G p (o + r • y) u}) :
    ∑ i, a i • v i = 0 := by
  sorry

end ConedPolytope
