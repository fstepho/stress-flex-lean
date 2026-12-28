module

public import StressFlex.Cycles
public import StressFlex.Directional
public import StressFlex.Examples
public import StressFlex.Planar
public import StressFlex.Polygon
public import StressFlex.Polytope
public import StressFlex.Pyramid
public import StressFlex.Simplex

/-! # The strong stress-flex problem

For each d = k + 3 ≥ 4, a concrete full-dimensional convex hull with d + 4
vertices, its exact graph and a violation at the interior point 0.
For d ≥ 3 the exterior examples use d + 2 vertices. The matching general
lower bound is simplex_stress_flex.
A vertex is exposed by itself, an edge by its two distinct endpoints.
All graph edges are oriented once, from smaller to larger index.
-/

namespace StressFlex.Family

public theorem interior_counterexample (k : ℕ) (hk : 0 < k) :
    Fintype.card (Vertex k) = (k + 3) + 4 ∧
    Function.Injective (p (k := k)) ∧
    (0 : Vec (k + 3)) ∈ interior (convexHull ℝ (Set.range (p (k := k)))) ∧
    (∀ i : Vertex k, Exposed i i) ∧
    (∀ i j : Vertex k, i ≠ j → (Exposed i j ↔
      (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i))) ∧
    (∀ e : Edge k, index (s e) < index (t e)) ∧
    (∀ e f : Edge k, s e = s f → t e = t f → e = f) ∧
    (∃ u w α, Flex s t (p (k := k)) u ∧ Stress s t p w α ∧ defect α u ≠ 0) :=
  ⟨size k, distinct hk, apex_interior k, vertices hk, fun _ _ h => edge_iff hk h,
    ordered, no_duplicates, v, weights 0 0, a, flex k, stress k, failure k⟩

/-- For 0 < k, the cone point used in the text, for the same polytope and the same graph.
It is the barycentre of the simplex and lies inside the hull. Only bars between
the prism and the simplex and bars to the cone point carry weight. -/
public theorem centre_counterexample (k : ℕ) :
    centre k ∈ interior (convexHull ℝ (Set.range (p (k := k)))) ∧
    centre k = ∑ j : Pole k, (1 / ((k : ℝ) + 1)) • p (.inr j) ∧
    (∀ e : Fin 9, weights (1/2) (0 : Vec k) (.inl e) = 0) ∧
    Flex s t (fun i => p i - centre k) v ∧
    Stress s t (fun i => p i - centre k) (weights (1/2) 0) a ∧
    defect a v = block ![-2,-2,0] (0 : Vec k) :=
  ⟨centre_interior k, centre_eq k, centre_weights k, axial_flex (1/2) 0,
    axial_stress (1/2) 0, discrepancy k⟩

end StressFlex.Family

namespace StressFlex.Pyramid

public theorem exterior_counterexample (k : ℕ) :
    Fintype.card (Vertex k) = (k + 3) + 2 ∧
    (∀ c : Vec (k + 3), ∀ b : ℝ, (∀ i, c ⬝ᵥ p i = b) → c = 0) ∧
    (0 : Vec (k + 3)) ∉ convexHull ℝ (Set.range (p (k := k))) ∧
    (∀ i j : Vertex k, i ≠ j → ∀ r : ℝ, p i ≠ r • p j) ∧
    (∀ i : Vertex k, Exposed i i) ∧
    (∀ i j : Vertex k, i ≠ j → (Exposed i j ↔
      (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i))) ∧
    (∀ e : Edge k, index (s e) < index (t e)) ∧
    (∀ e f : Edge k, s e = s f → t e = t f → e = f) ∧
    (∃ u b α, Flex s t (p (k := k)) u ∧ Stress s t p b α ∧ defect α u ≠ 0) :=
  ⟨size k, full_dimension, apex_exterior k, fun _ _ h => no_radial_pair h, vertices,
    fun _ _ h => edge_iff h, ordered, no_duplicates, v, w, a, flex k, stress k, failure k⟩

end StressFlex.Pyramid
