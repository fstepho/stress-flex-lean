module

public import Mathlib
public import StressFlex

/-!
# Proofs of the statements in `Challenge`

The definitions and statements repeat those of `Challenge` word for word. The library lists the
edges of a framework by two maps `s` and `t` and puts the cone point at zero. The lemmas below
translate between the two descriptions.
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

/-! ## Points in no common hyperplane -/

private theorem full_of_span {p : Fin n → Fin d → ℝ} (h : affineSpan ℝ (Set.range p) = ⊤)
    (c : Fin d → ℝ) (b : ℝ) (hc : ∀ i, c ⬝ᵥ p i = b) : c = 0 := by
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ c
  have hle : affineSpan ℝ (Set.range p) ≤ (affineSpan ℝ {b}).comap f.toAffineMap := by
    rw [affineSpan_le]
    rintro _ ⟨i, rfl⟩
    simpa [f] using hc i
  have hall (x : Fin d → ℝ) : c ⬝ᵥ x = b := by
    have hx : x ∈ (affineSpan ℝ {b}).comap f.toAffineMap := hle (h ▸ AffineSubspace.mem_top ℝ _ x)
    simpa [f] using hx
  have hb : b = 0 := by simpa using (hall 0).symm
  exact dotProduct_self_eq_zero.mp ((hall c).trans hb)

private theorem span_of_full [Nonempty (Fin n)] {p : Fin n → Fin d → ℝ}
    (h : ∀ c : Fin d → ℝ, ∀ b : ℝ, (∀ i, c ⬝ᵥ p i = b) → c = 0) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ).mpr (Set.range_nonempty p)), direction_affineSpan]
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let i₀ : Fin n := Classical.arbitrary _
  have hc (x : Fin d → ℝ) : (dotProductEquiv ℝ (Fin d)).symm f ⬝ᵥ x = f x := by
    rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
  have hz := h ((dotProductEquiv ℝ (Fin d)).symm f) (f (p i₀)) fun i => by
    rw [hc, ← sub_eq_zero, ← map_sub]
    exact hle (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀))
  exact hf (by simpa using hz)

/-! ## From a listed framework to its graph -/

section Listed

variable {V E : Type} {s t : E → V} {q u : V → Fin d → ℝ} {w : E → ℝ} {α : V → ℝ}

/-- Exposure of vertices and edges, read through a numbering of the vertices. -/
private theorem exposed_iff (φ : Fin n ≃ V) (c : Fin d → ℝ) (i j : Fin n) :
    (∀ l, l ≠ i → l ≠ j → c ⬝ᵥ q (φ l) < c ⬝ᵥ q (φ i)) ↔
      ∀ l, l ≠ φ i → l ≠ φ j → c ⬝ᵥ q l < c ⬝ᵥ q (φ i) := by
  constructor
  · intro h l hi hj
    simpa using h (φ.symm l) (fun e => hi (by simp [← e])) (fun e => hj (by simp [← e]))
  · intro h l hi hj
    exact h (φ l) (φ.injective.ne hi) (φ.injective.ne hj)

private theorem edgeGraph_adj (φ : Fin n ≃ V)
    (h : ∀ i j, i ≠ j → ((∃ c : Fin d → ℝ, c ⬝ᵥ q i = c ⬝ᵥ q j ∧
      ∀ l, l ≠ i → l ≠ j → c ⬝ᵥ q l < c ⬝ᵥ q i) ↔
      (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i)))
    (hne : ∀ e, s e ≠ t e) (i j : Fin n) :
    (edgeGraph (q ∘ φ)).Adj i j ↔
      (∃ e, s e = φ i ∧ t e = φ j) ∨ (∃ e, s e = φ j ∧ t e = φ i) := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, Function.comp_apply, exposed_iff (q := q) φ]
  constructor
  · rintro ⟨hij, h' | h'⟩
    · exact (h _ _ (φ.injective.ne hij)).mp h'
    · exact ((h _ _ (φ.injective.ne hij.symm)).mp h').symm
  · intro h'
    have hij : φ i ≠ φ j := by
      rcases h' with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
      · rw [← hs, ← ht]; exact hne e
      · rw [← hs, ← ht]; exact (hne e).symm
    exact ⟨fun e => hij (congrArg φ e), Or.inl ((h _ _ hij).mpr h')⟩

variable [Fintype V] [DecidableEq V]

/-- The bar `e` seen from the joint `x`. -/
private theorem bar_sum (e : E) (x : V) :
    ∑ y, (if (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x) then w e else 0) • (q y - q x) =
      ((if s e = x then w e else 0) - (if t e = x then w e else 0)) • (q (t e) - q (s e)) := by
  by_cases hs : s e = x <;> by_cases ht : t e = x
  · subst hs
    simp [ht, ite_smul]
  · subst hs
    simp [ht, ite_smul]
  · subst ht
    simp [hs, ite_smul, ← smul_neg]
  · simp [hs, ht]

variable [Fintype E]

private theorem transfer (φ : Fin n ≃ V) {G : SimpleGraph (Fin n)}
    (hG : ∀ i j, G.Adj i j ↔
      (∃ e, s e = φ i ∧ t e = φ j) ∨ (∃ e, s e = φ j ∧ t e = φ i))
    (hu : StressFlex.Flex s t q u) (hw : StressFlex.Stress s t q w α)
    (hd : StressFlex.defect α u ≠ 0) :
    ∃ ω a v, Stress G (q ∘ φ) 0 ω a ∧ Flex G (q ∘ φ) 0 v ∧ ∑ i, a i • v i ≠ 0 := by
  refine ⟨fun i j => ∑ e, if (s e = φ i ∧ t e = φ j) ∨ (s e = φ j ∧ t e = φ i) then w e else 0,
    α ∘ φ, u ∘ φ, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    exact Finset.sum_congr rfl fun e _ => if_congr or_comm rfl rfl
  · intro i j h
    exact Finset.sum_eq_zero fun e _ => ite_eq_right fun he =>
      h ((hG i j).mpr (he.imp (⟨e, ·⟩) (⟨e, ·⟩)))
  · intro i
    have h := hw (φ i)
    simp only [Function.comp_apply, sub_zero, Finset.sum_smul]
    rw [Finset.sum_comm, ← h]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← bar_sum]
    exact Equiv.sum_comp φ fun y =>
      (if (s e = φ i ∧ t e = y) ∨ (s e = y ∧ t e = φ i) then w e else 0) • (q y - q (φ i))
  · intro i
    simpa using hu.1 (φ i)
  · intro i j h
    rcases (hG i j).mp h with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
    · simpa [hs, ht] using hu.2 e
    · have he := hu.2 e
      rw [hs, ht, ← neg_sub, ← neg_sub (u (φ j)), neg_dotProduct_neg] at he
      exact he
  · exact (Equiv.sum_comp φ fun y => α y • u y).trans_ne hd

end Listed

/-! ## From a graph to a listed framework

Every edge is listed in both directions with half of its weight. -/

section Graph

variable {G : SimpleGraph (Fin n)} {p : Fin n → Fin d → ℝ} {o : Fin d → ℝ}
  {ω : Fin n → Fin n → ℝ} {a : Fin n → ℝ} {v : Fin n → Fin d → ℝ}

private abbrev Dir (G : SimpleGraph (Fin n)) := {e : Fin n × Fin n // G.Adj e.1 e.2}

private theorem Flex.listed (h : Flex G p o v) :
    StressFlex.Flex (fun e : Dir G => e.1.1) (fun e => e.1.2) (fun i => p i - o) v :=
  ⟨h.1, fun e => by simpa using h.2 _ _ e.2⟩

private theorem Stress.listed [DecidableRel G.Adj] (h : Stress G p o ω a) :
    StressFlex.Stress (fun e : Dir G => e.1.1) (fun e => e.1.2) (fun i => p i - o)
      (fun e => ω e.1.1 e.1.2 / 2) a := by
  intro i
  let F : Fin n × Fin n → Fin d → ℝ := fun e =>
    ((if e.1 = i then ω e.1 e.2 / 2 else 0) - (if e.2 = i then ω e.1 e.2 / 2 else 0)) •
      (p e.2 - p e.1)
  have hF : ∑ e : Dir G, F e.1 = ∑ e, F e := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e : Fin n × Fin n => G.Adj e.1 e.2) F,
      left_eq_add]
    exact Finset.sum_eq_zero fun e _ => by simp [F, h.2.1 _ _ e.2]
  simp only [sub_sub_sub_cancel_right]
  refine (hF.trans ?_).trans (h.2.2 i)
  simp only [F, Fintype.sum_prod_type, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
  rw [Finset.sum_comm (f := fun x y => if y = i then (ω x y / 2) • (p y - p x) else 0)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.1 j i, ← neg_sub (p j) (p i), smul_neg, sub_neg_eq_add, ← add_smul, add_halves]

end Graph

/-! ## The four theorems -/

/-- **Theorem 1.1(b).** In every dimension `d ≥ 4` the conjecture fails for a convex polytope
with `d + 4` vertices and a cone point in its interior. -/
theorem interior_counterexample (d : ℕ) (hd : 4 ≤ d) :
    ∃ (p : Fin (d + 4) → Fin d → ℝ) (o : Fin d → ℝ),
      IsPolytope p ∧ o ∈ interior (convexHull ℝ (Set.range p)) ∧
      ∃ ω a v, Stress (edgeGraph p) p o ω a ∧ Flex (edgeGraph p) p o v ∧
        ∑ i, a i • v i ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨hcard, -, hin, hvert, hedge, hord, -, u, w, α, hu, hw, hd'⟩ :=
    StressFlex.Family.interior_counterexample k (by omega)
  let φ : Fin (k + 3 + 4) ≃ StressFlex.Family.Vertex k := (Fintype.equivFinOfCardEq hcard).symm
  have hr : Set.range (StressFlex.Family.p ∘ φ) = Set.range StressFlex.Family.p :=
    φ.surjective.range_comp _
  refine ⟨StressFlex.Family.p ∘ φ, 0, ⟨?_, fun i => ?_⟩, by rwa [hr],
    transfer φ (edgeGraph_adj φ hedge fun e he => (hord e).ne (by rw [he])) hu hw hd'⟩
  · rw [hr, ← interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact ⟨0, hin⟩
  · obtain ⟨c, -, hc⟩ := hvert (φ i)
    exact ⟨c, fun l hl => hc _ (φ.injective.ne hl) (φ.injective.ne hl)⟩

/-- **Theorem 1.4(a), existence.** In every dimension `d ≥ 3` the conjecture fails for a convex
polytope with `d + 2` vertices and a cone point outside it. -/
theorem exterior_counterexample (d : ℕ) (hd : 3 ≤ d) :
    ∃ (p : Fin (d + 2) → Fin d → ℝ) (o : Fin d → ℝ),
      IsPolytope p ∧ o ∉ convexHull ℝ (Set.range p) ∧
      ∃ ω a v, Stress (edgeGraph p) p o ω a ∧ Flex (edgeGraph p) p o v ∧
        ∑ i, a i • v i ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨hcard, hfull, hout, -, hvert, hedge, hord, -, u, w, α, hu, hw, hd'⟩ :=
    StressFlex.Pyramid.exterior_counterexample k
  let φ : Fin (k + 3 + 2) ≃ StressFlex.Pyramid.Vertex k := (Fintype.equivFinOfCardEq hcard).symm
  have hr : Set.range (StressFlex.Pyramid.p ∘ φ) = Set.range StressFlex.Pyramid.p :=
    φ.surjective.range_comp _
  refine ⟨StressFlex.Pyramid.p ∘ φ, 0, ⟨?_, fun i => ?_⟩, by rwa [hr],
    transfer φ (edgeGraph_adj φ hedge fun e he => (hord e).ne (by rw [he])) hu hw hd'⟩
  · exact span_of_full fun c b h => hfull c b fun x => by simpa using h (φ.symm x)
  · obtain ⟨c, -, hc⟩ := hvert (φ i)
    exact ⟨c, fun l hl => hc _ (φ.injective.ne hl) (φ.injective.ne hl)⟩

/-- **Theorem 1.4(a), minimality.** The conjecture holds for every `d`-polytope with fewer than
`d + 2` vertices, wherever the cone point lies. -/
theorem orthogonal_of_few_vertices (hn : n < d + 2) {p : Fin n → Fin d → ℝ} {o : Fin d → ℝ}
    {ω : Fin n → Fin n → ℝ} {a : Fin n → ℝ} {v : Fin n → Fin d → ℝ} (hp : IsPolytope p)
    (hω : Stress (edgeGraph p) p o ω a) (hv : Flex (edgeGraph p) p o v) :
    ∑ i, a i • v i = 0 := by
  classical
  refine StressFlex.simplex_stress_flex (p := fun i => p i - o) (fun c b h => ?_)
    (by simpa using Nat.le_of_lt_succ hn) (fun i j hij h => ?_) hv.listed hω.listed
  · exact full_of_span hp.1 c (b + c ⬝ᵥ o) fun i => by rw [← h i, dotProduct_sub, sub_add_cancel]
  · obtain ⟨c, he, hc⟩ := h
    simp only [dotProduct_sub, sub_left_inj, sub_lt_sub_iff_right] at he hc
    exact Or.inl ⟨⟨(i, j), (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij, Or.inl ⟨c, he, hc⟩⟩⟩,
      rfl, rfl⟩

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
  classical
  refine StressFlex.stress_flex_of_limits hv.listed hω.listed fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact Or.inl (subset_closure ⟨1, one_ne_zero, _, by simpa using hω.listed⟩)
  · refine (h y hy).imp (fun ha => closure_mono ?_ ha) (fun hu => closure_mono ?_ hu)
    · rintro b ⟨r, hr, ω', hb⟩
      exact ⟨r, hr, _, by simpa only [sub_sub] using hb.listed⟩
    · rintro u ⟨r, hr, hu⟩
      exact ⟨r, hr, by simpa only [sub_sub] using hu.listed⟩

end ConedPolytope
