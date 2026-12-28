module

public import StressFlex.Basic
import Mathlib.Tactic

/-! # Isolated pairs in the plane

Work with the normals of the isolating half-planes. In a pencil of normals
`v + t • y`, membership of a point on the positive side of `y` is monotone
in `t`. This replaces the cyclic ordering of the vectors in §5.3.

Restrict to pairs with nonzero coefficient. Evaluating where a factor
vanishes forces two disjoint pairs. Monotonicity then forces two pairs
isolated by opposite normals `y` and `-y` (see `opposite`). All remaining
indices lie on the axis perpendicular to `y`. The two pencils through
a third normal and its negative are handled by `forward` and `mixed`,
using evaluations that annul two factors at once.
-/

namespace StressFlex
open Matrix

namespace Planar

private def Basis₂ (u v : Vec 2) : Prop := u 0 * v 1 - u 1 * v 0 ≠ 0

private theorem coordinates {u v : Vec 2} (h : Basis₂ u v) (z : Vec 2) :
    ∃ a b : ℝ, z = a • u + b • v := by
  unfold Basis₂ at h
  refine ⟨(z 0 * v 1 - z 1 * v 0) / (u 0 * v 1 - u 1 * v 0),
    (u 0 * z 1 - u 1 * z 0) / (u 0 * v 1 - u 1 * v 0), ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
  rw [eq_div_iff h]
  fin_cases i <;> simp <;> ring

private theorem parallel {u v : Vec 2} (hu : u ≠ 0) (h : ¬ Basis₂ u v) :
    ∃ a : ℝ, v = a • u := by
  have hd := not_ne_iff.mp h
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      funext i
      fin_cases i
      · exact h₀
      · exact hz
    simp [h₀, h₁] at hd
    refine ⟨v 1 / u 1, ?_⟩
    funext i
    fin_cases i <;> simp [h₀, h₁, hd]
  refine ⟨v 0 / u 0, ?_⟩
  funext i
  fin_cases i
  · simp [h₀]
  · simp
    field_simp
    linear_combination hd

/-- Index only the terms with nonzero coefficient in a putative relation. -/
private structure Diagram (n : ℕ) (E : Type) [Fintype E] where
  large : 7 ≤ n
  w : Fin n → Vec 2
  nonzero : ∀ i, w i ≠ 0
  a : E → Fin n
  b : E → Fin n
  lt : ∀ e, a e < b e
  inj : ∀ {e f}, a e = a f → b e = b f → e = f
  u : E → Vec 2
  sign : ∀ e i, 0 < u e ⬝ᵥ w i ↔ i = a e ∨ i = b e
  c : E → ℝ
  active : ∀ e, c e ≠ 0
  rel : ∀ (t : ℝ) (x : Vec 2),
    ∑ e, c e * ((t + x ⬝ᵥ w (a e)) * (t + x ⬝ᵥ w (b e))) = 0

namespace Diagram

variable {n : ℕ} {E : Type} [Fintype E] (D : Diagram n E)

private def pair (e : E) : Finset (Fin n) := {D.a e, D.b e}

private noncomputable def Y (x : Vec 2) (i : Fin n) : ℝ := x ⬝ᵥ D.w i

private def Cuts (x : Vec 2) (e : E) : Prop := ∀ i, 0 < D.Y x i ↔ i ∈ D.pair e

private theorem left (e : E) : D.a e ∈ D.pair e := by simp [pair]

private theorem right (e : E) : D.b e ∈ D.pair e := by simp [pair]

private theorem card (e : E) : (D.pair e).card = 2 := Finset.card_pair (D.lt e).ne

private theorem eq_of_sub {e f : E} (h : D.pair e ⊆ D.pair f) : e = f := by
  have ha := h (D.left e)
  have hb := h (D.right e)
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have he := D.lt e
  have hf := D.lt f
  exact D.inj (by omega) (by omega)

private theorem outside {e f : E} (h : e ≠ f) : ∃ i ∈ D.pair e, i ∉ D.pair f :=
  Finset.not_subset.mp (fun hs => h (D.eq_of_sub hs))

private theorem spare (e f g : E) :
    ∃ i, i ∉ D.pair e ∧ i ∉ D.pair f ∧ i ∉ D.pair g := by
  have h : (D.pair e ∪ D.pair f ∪ D.pair g).card < (Finset.univ : Finset (Fin n)).card := by
    have h₁ := Finset.card_union_le (D.pair e) (D.pair f)
    have h₂ := Finset.card_union_le (D.pair e ∪ D.pair f) (D.pair g)
    have := D.large
    simp only [D.card, Finset.card_univ, Fintype.card_fin] at h₁ h₂ ⊢
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨i, by simpa [or_assoc] using hi⟩

private theorem normal (e : E) : D.Cuts (D.u e) e := by
  intro i
  simpa only [Y, pair, Finset.mem_insert, Finset.mem_singleton] using D.sign e i

variable {D} {e f p q : E} {y v : Vec 2} {i : Fin n}

private theorem Cuts.pos (h : D.Cuts y p) (hi : i ∈ D.pair p) : 0 < D.Y y i :=
  (h i).mpr hi

private theorem Cuts.le (h : D.Cuts y p) (hi : i ∉ D.pair p) : D.Y y i ≤ 0 :=
  le_of_not_gt (fun h' => hi ((h i).mp h'))

private theorem Cuts.ne (h : D.Cuts y p) : y ≠ 0 := by
  intro hy
  simpa [Y, hy] using h.pos (D.left p)

private theorem Cuts.unique (h : D.Cuts y p) (h' : D.Cuts y q) : p = q :=
  D.eq_of_sub fun i hi => (h' i).mp (h.pos hi)

variable (D)

private theorem Y_neg (x : Vec 2) (i : Fin n) : D.Y (-x) i = -D.Y x i :=
  neg_dotProduct _ _

private theorem Y_add (v y : Vec 2) (t : ℝ) (i : Fin n) :
    D.Y (v + t • y) i = D.Y v i + t * D.Y y i := by
  simp only [Y, add_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem not_both_zero (h : Basis₂ y v) (i : Fin n)
    (hy : D.Y y i = 0) (hv : D.Y v i = 0) : False := by
  obtain ⟨a, b, hab⟩ := coordinates h (D.w i)
  apply D.nonzero i
  apply dotProduct_self_eq_zero.mp
  rw [hab, add_dotProduct, smul_dotProduct, smul_dotProduct, ← hab]
  unfold Y at hy hv
  simp [hy, hv]

private noncomputable def prod (t : ℝ) (x : Vec 2) (e : E) : ℝ :=
  (t + D.Y x (D.a e)) * (t + D.Y x (D.b e))

/-- If one product changes between two evaluations, some other product must change. -/
private theorem another (e : E) (t : ℝ) (x : Vec 2) (s : ℝ) (z : Vec 2)
    (h : D.prod t x e ≠ D.prod s z e) :
    ∃ f, f ≠ e ∧ D.prod t x f ≠ D.prod s z f := by
  by_contra! hsame
  have H : ∑ f, D.c f * (D.prod t x f - D.prod s z f) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((D.rel t x).trans (D.rel s z).symm)
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)
    (fun f _ hf => by rw [hsame f hf, sub_self, mul_zero])] at H
  exact mul_ne_zero (D.active e) (sub_ne_zero.mpr h) H

private theorem survives (e : E) (t : ℝ) (x : Vec 2)
    (h : ∀ i ∈ D.pair e, t + D.Y x i ≠ 0) :
    ∃ f, f ≠ e ∧ ∀ i ∈ D.pair f, t + D.Y x i ≠ 0 := by
  have iff_prod (f : E) : D.prod t x f ≠ D.prod 0 0 f ↔ ∀ i ∈ D.pair f, t + D.Y x i ≠ 0 := by
    simp [prod, pair, Y, not_or]
  obtain ⟨f, hf, h'⟩ := D.another e t x 0 0 ((iff_prod e).mpr h)
  exact ⟨f, hf, (iff_prod f).mp h'⟩

/-- On the plane where the factor at i vanishes, both factors of e can be
made strictly positive by using its isolating normal. -/
private theorem avoid (e : E) (i : Fin n) (hi : i ∉ D.pair e) :
    ∃ f, f ≠ e ∧ i ∉ D.pair f := by
  obtain ⟨f, hf, h⟩ := D.survives e (-D.Y (D.u e) i) (D.u e) fun _ hj =>
    (add_pos_of_nonneg_of_pos (neg_nonneg.mpr ((D.normal e).le hi)) ((D.normal e).pos hj)).ne'
  exact ⟨f, hf, fun h' => h i h' (neg_add_cancel _)⟩

variable {D}

private theorem Cuts.scale (h : D.Cuts y p) {a : ℝ} (ha : 0 < a) :
    D.Cuts (a • y) p := by
  intro i
  rw [← h i]
  simp [Y, ha, mul_pos_iff_of_pos_left]

private theorem Cuts.collinear (h : D.Cuts y p) (h' : D.Cuts v q) (hb : ¬ Basis₂ y v) :
    q = p ∨ D.Cuts (-y) q := by
  obtain ⟨a, rfl⟩ := parallel h.ne hb
  rcases lt_trichotomy 0 a with ha | ha | ha
  · exact Or.inl (h'.unique (h.scale ha))
  · exact (h'.ne (by rw [← ha, zero_smul])).elim
  · right
    have := h'.scale (inv_pos.mpr (neg_pos.mpr ha))
    rwa [inv_neg, neg_smul, inv_smul_smul₀ ha.ne] at this

private theorem Cuts.disjoint (h : D.Cuts y p) (h' : D.Cuts (-y) q) :
    Disjoint (D.pair p) (D.pair q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hi' := h'.pos hj
  rw [D.Y_neg] at hi'
  exact (not_lt_of_ge (neg_nonpos.mpr (h.pos hi).le)) hi'

variable (D)

/-- A pair with the common vertex i and one further specified vertex is unique. -/
private theorem two {i j : Fin n} (h : i ≠ j) (hi : i ∈ D.pair e) (hj : j ∈ D.pair e) :
    D.pair e = {i, j} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [D.card, Finset.card_pair h])
  exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

private theorem common {i : Fin n} (hi : i ∈ D.pair e) (hi' : i ∈ D.pair f)
    {j : Fin n} (hj : j ∈ D.pair e) (hj' : j ∈ D.pair f) (hef : e ≠ f) : i = j := by
  by_contra h
  exact hef (D.eq_of_sub (by rw [D.two h hi hj, D.two h hi' hj']))

/-- At most two isolated pairs can pass through a given index. -/
private theorem no_star (hef : e ≠ f) (hep : e ≠ p) (hfp : f ≠ p)
    (he : i ∈ D.pair e) (hf : i ∈ D.pair f) (hp : i ∈ D.pair p) : False := by
  have hb : Basis₂ (D.u e) (D.u f) := by
    by_contra h
    have h' := ((D.normal e).collinear (D.normal f) h).resolve_left hef.symm
    exact Finset.disjoint_left.mp ((D.normal e).disjoint h') he hf
  obtain ⟨a, b, hab⟩ := coordinates hb (D.u p)
  have lin (k : Fin n) : D.Y (D.u p) k = a * D.Y (D.u e) k + b * D.Y (D.u f) k := by
    simp [Y, hab, add_dotProduct, smul_dotProduct]
  have excl {r s : E} (hr : i ∈ D.pair r) (hs : i ∈ D.pair s)
      (hrs : r ≠ s) (hrp : r ≠ p) :
      ∃ j ∈ D.pair r, j ∉ D.pair s ∧ j ∉ D.pair p := by
    obtain ⟨j, hj, hj'⟩ := D.outside hrp
    exact ⟨j, hj, fun hj'' => hj' (D.common hr hs hj hj'' hrs ▸ hp), hj'⟩
  have hi := (D.normal p).pos hp
  rw [lin] at hi
  by_cases ha : a ≤ 0
  · have hb' : 0 < b := by
      by_contra! h
      exact hi.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha ((D.normal e).pos he).le)
        (mul_nonpos_of_nonpos_of_nonneg h ((D.normal f).pos hf).le))
    obtain ⟨j, hj, hje, hjp⟩ := excl hf he hef.symm hfp
    apply ((D.normal p).le hjp).not_gt
    rw [lin]
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos ha ((D.normal e).le hje))
      (mul_pos hb' ((D.normal f).pos hj))
  have ha' := lt_of_not_ge ha
  by_cases hb' : b ≤ 0
  · obtain ⟨j, hj, hjf, hjp⟩ := excl he hf hef hep
    apply ((D.normal p).le hjp).not_gt
    rw [lin]
    exact add_pos_of_pos_of_nonneg (mul_pos ha' ((D.normal e).pos hj))
      (mul_nonneg_of_nonpos_of_nonpos hb' ((D.normal f).le hjf))
  obtain ⟨j, hj, hje⟩ := D.outside hep.symm
  have hjf : j ∉ D.pair f := fun hj' => hje (D.common hp hf hj hj' hfp.symm ▸ he)
  have hj' := (D.normal p).pos hj
  rw [lin] at hj'
  exact hj'.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha'.le ((D.normal e).le hje))
    (mul_nonpos_of_nonneg_of_nonpos (lt_of_not_ge hb').le ((D.normal f).le hjf)))

private theorem disjoint_pair (e : E) : ∃ p q, Disjoint (D.pair p) (D.pair q) := by
  by_contra! hn
  have meet (p q : E) := Finset.not_disjoint_iff.mp (hn p q)
  obtain ⟨f, hf, _⟩ := D.survives e 1 0 (by simp [Y])
  obtain ⟨i, hie, hif⟩ := meet e f
  obtain ⟨j, hjf, hje⟩ := D.outside hf
  obtain ⟨g, hg, hjg⟩ := D.avoid e j hje
  obtain ⟨k, hkf, hkg⟩ := meet f g
  have hij : i ≠ j := by rintro rfl; contradiction
  rw [D.two hij hif hjf] at hkf
  have hik := (Finset.mem_insert.mp hkf).resolve_right (by simpa using
    (show k ≠ j from fun hk => hjg (hk ▸ hkg)))
  exact D.no_star hf.symm hg.symm (fun h => hjg (h ▸ hjf)) hie hif (hik ▸ hkg)

/-- Vary the normal along an affine line, up to positive rescaling. -/
private def Pencil (y v : Vec 2) (e : E) : Prop := ∃ t : ℝ, D.Cuts (v + t • y) e

private theorem pencil_of_pos {a b : ℝ} (hb : 0 < b) (hu : D.u e = a • y + b • v) :
    D.Pencil y v e := by
  refine ⟨b⁻¹ * a, ?_⟩
  have h := (D.normal e).scale (inv_pos.mpr hb)
  rwa [hu, smul_add, inv_smul_smul₀ hb.ne', smul_smul, add_comm] at h

private theorem pencils (hb : Basis₂ y v) (e : E) (hp : D.Cuts y p) (he : e ≠ p)
    (hn : ¬ D.Cuts (-y) e) : D.Pencil y v e ∨ D.Pencil y (-v) e := by
  obtain ⟨a, b, hab⟩ := coordinates hb (D.u e)
  rcases lt_trichotomy 0 b with h | h | h
  · exact Or.inl (D.pencil_of_pos h hab)
  · rw [← h, zero_smul, add_zero] at hab
    have hc : ¬ Basis₂ y (D.u e) := by
      rw [hab]
      simp only [Basis₂, not_ne_iff, Pi.smul_apply, smul_eq_mul]
      ring
    exact (hn ((hp.collinear (D.normal e) hc).resolve_left he)).elim
  · exact Or.inr (D.pencil_of_pos (a := a) (neg_pos.mpr h)
      (by rwa [neg_smul, smul_neg, neg_neg]))

/-- Among the two positive indices of y, one enters the open half-plane first.
It occurs in every pair of this pencil that meets p. -/
private theorem cover (hp : D.Cuts y p) (v : Vec 2) :
    ∃ i ∈ D.pair p, ∀ e, D.Pencil y v e → i ∉ D.pair e → Disjoint (D.pair p) (D.pair e) := by
  by_cases h : ∀ e, D.Pencil y v e → D.a p ∉ D.pair e → Disjoint (D.pair p) (D.pair e)
  · exact ⟨_, D.left p, h⟩
  push Not at h
  obtain ⟨f, ⟨s, hs⟩, ha, hf⟩ := h
  obtain ⟨j, hj, hj'⟩ := Finset.not_disjoint_iff.mp hf
  refine ⟨_, D.right p, ?_⟩
  rintro e ⟨t, ht⟩ hb
  by_contra he
  obtain ⟨k, hk, hk'⟩ := Finset.not_disjoint_iff.mp he
  have mono {i : Fin n} {a b : ℝ} (hi : i ∈ D.pair p) (hab : a ≤ b) :
      D.Y (v + a • y) i ≤ D.Y (v + b • y) i := by
    rw [D.Y_add, D.Y_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hab (hp.pos hi).le) _
  rcases le_total s t with hst | hst
  · have hje := (ht j).mp ((hs.pos hj').trans_le (mono hj hst))
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ha hj'
    · exact hb hje
  · have hkf := (hs k).mp ((ht.pos hk').trans_le (mono hk hst))
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ha hkf
    · exact hb hk'

/-- Apply the relation to avoid the first index. If the resulting pair belongs
to the pencil, it must have an index outside both p and q. -/
private theorem escape (hp : D.Cuts y p) (hd : Disjoint (D.pair p) (D.pair q)) (v : Vec 2) :
    ∃ e, e ≠ p ∧ e ≠ q ∧ (D.Pencil y v e → ∃ k ∈ D.pair e, k ∉ D.pair p ∧ k ∉ D.pair q) := by
  obtain ⟨i, hi, h⟩ := D.cover hp v
  obtain ⟨e, he, hie⟩ := D.avoid q i (Finset.disjoint_left.mp hd hi)
  refine ⟨e, fun h' => hie (h' ▸ hi), he, fun hpen => ?_⟩
  obtain ⟨k, hk, hkq⟩ := D.outside he
  exact ⟨k, hk, Finset.disjoint_left.mp (h e hpen hie).symm hk, hkq⟩

/-- Two active pairs have opposite isolating normals. Otherwise use any two
disjoint pairs as coordinates. A normal negative in both coordinates would
pick up every index outside their union, of which there are at least three. -/
private theorem opposite (e : E) : ∃ (y : Vec 2) (p q : E), D.Cuts y p ∧ D.Cuts (-y) q := by
  by_contra! h
  obtain ⟨p, q, hd⟩ := D.disjoint_pair e
  have hp := D.normal p
  have hq := D.normal q
  have hb : Basis₂ (D.u p) (D.u q) := by
    by_contra hn
    rcases hp.collinear hq hn with he | ho
    · exact Finset.disjoint_left.mp hd (D.left p) (he ▸ D.left p)
    · exact h _ _ _ hp ho
  obtain ⟨r, hrp, hrq, hr⟩ := D.escape hp hd (D.u q)
  have dominates {t : ℝ} (ht : t ≤ 0) (hc : D.Cuts (D.u q + t • D.u p) r) : False := by
    apply hrq
    symm
    apply D.eq_of_sub
    intro i hi
    apply (hc i).mp
    rw [D.Y_add]
    exact add_pos_of_pos_of_nonneg (hq.pos hi)
      (mul_nonneg_of_nonpos_of_nonpos ht (hp.le (Finset.disjoint_left.mp hd.symm hi)))
  rcases D.pencils hb r hp hrp (h _ _ _ hp) with hpos | ⟨t, ht⟩
  · obtain ⟨k, hk, hkp, hkq⟩ := hr hpos
    obtain ⟨t, ht⟩ := hpos
    have ht' : 0 < t := lt_of_not_ge (fun h' => dominates h' ht)
    have h' := ht.pos hk
    rw [D.Y_add] at h'
    exact h'.not_ge (add_nonpos (hq.le hkq) (mul_nonpos_of_nonneg_of_nonpos ht'.le (hp.le hkp)))
  · rcases lt_trichotomy 0 t with ht' | ht' | ht'
    · apply hrp
      symm
      apply D.eq_of_sub
      intro i hi
      apply (ht i).mp
      rw [D.Y_add, D.Y_neg]
      exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr (hq.le (Finset.disjoint_left.mp hd hi)))
        (mul_pos ht' (hp.pos hi))
    · rw [← ht', zero_smul, add_zero] at ht
      exact h _ _ _ hq ht
    · obtain ⟨k, hkp, hkq, hkr⟩ := D.spare p q r
      have hk := ht.le hkr
      rw [D.Y_add, D.Y_neg] at hk
      have hk' := mul_nonneg_of_nonpos_of_nonpos ht'.le (hp.le hkp)
      have hq' := hq.le hkq
      have hz : t * D.Y (D.u p) k = 0 := by linarith
      exact D.not_both_zero hb k ((mul_eq_zero.mp hz).resolve_left ht'.ne) (by linarith)

variable {D}

private theorem Cuts.neg (hq : D.Cuts (-y) q) (hi : i ∈ D.pair q) : D.Y y i < 0 := by
  simpa only [D.Y_neg, neg_pos] using hq.pos hi

private theorem Cuts.axis (hp : D.Cuts y p) (hq : D.Cuts (-y) q) (i : Fin n) :
    D.Y y i = 0 ↔ i ∉ D.pair p ∧ i ∉ D.pair q := by
  rw [← hp i, ← hq i, D.Y_neg, neg_pos, not_lt, not_lt]
  exact le_antisymm_iff

private theorem Pencil.flip (h : D.Pencil y v e) : D.Pencil (-y) v e := by
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, by simpa using ht⟩

private theorem Pencil.axis (h : D.Pencil y v e) (hi : D.Y y i = 0) :
    0 < D.Y v i ↔ i ∈ D.pair e := by
  obtain ⟨t, ht⟩ := h
  simpa only [D.Y_add, hi, mul_zero, add_zero] using ht i

variable (D)

/-- Compare with the value at x = 0. Choosing t and the scale of y from
the two negative projections preserves the product on q as well as all
products on the axis, while strictly increasing the product on p. -/
private theorem off_axis (hp : D.Cuts y p) (hq : D.Cuts (-y) q) :
    ∃ r, r ≠ p ∧ r ≠ q ∧ ∃ i ∈ D.pair r, D.Y y i ≠ 0 := by
  let t := D.Y y (D.a q) * D.Y y (D.b q)
  let s := -(D.Y y (D.a q) + D.Y y (D.b q))
  have ha := hq.neg (D.left q)
  have hb := hq.neg (D.right q)
  have ht : 0 < t := mul_pos_of_neg_of_neg ha hb
  have hs : 0 < s := neg_pos.mpr (add_neg ha hb)
  have gain (i : Fin n) (hi : i ∈ D.pair p) : t < t + D.Y (s • y) i := by
    apply lt_add_of_pos_right
    simpa only [Y, smul_dotProduct, smul_eq_mul] using mul_pos hs (hp.pos hi)
  have change_p : D.prod t (s • y) p ≠ D.prod t 0 p := by
    have hg := gain _ (D.left p)
    have hg' := gain _ (D.right p)
    have h := mul_lt_mul hg hg'.le ht (ht.trans hg).le
    simpa [prod, Y] using h.ne'
  obtain ⟨r, hrp, hr⟩ := D.another p t (s • y) t 0 change_p
  have hrq : r ≠ q := by
    rintro rfl
    apply hr
    simp [prod, t, s, Y, smul_dotProduct]
    ring
  refine ⟨r, hrp, hrq, ?_⟩
  by_contra! h
  apply hr
  have h₁ := h _ (D.left r)
  have h₂ := h _ (D.right r)
  unfold Y at h₁ h₂
  simp [prod, Y, smul_dotProduct, h₁, h₂]

/-- At least two indices remain outside p, q and r since r meets p or q.
They force the entire pair for any normal in the opposite pencil. -/
private theorem reverse_pair {r : E} (hp : D.Cuts y p) (hq : D.Cuts (-y) q)
    (hb : Basis₂ y (D.u r)) (hi : i ∈ D.pair r) (hy : D.Y y i ≠ 0)
    (he : D.Pencil y (-D.u r) e) :
    D.pair e = (D.pair p ∪ D.pair q ∪ D.pair r)ᶜ := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hj
    have hz := (hp.axis hq j).mpr hj.1
    apply (he.axis hz).mp
    rw [D.Y_neg, neg_pos]
    exact lt_of_le_of_ne ((D.normal r).le hj.2) (D.not_both_zero hb j hz)
  · have h₁ := Finset.card_union_le (D.pair p) (D.pair q)
    have h₂ := Finset.card_union_add_card_inter (D.pair p ∪ D.pair q) (D.pair r)
    have h₃ : 0 < ((D.pair p ∪ D.pair q) ∩ D.pair r).card := by
      apply Finset.card_pos.mpr
      refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
      by_contra h
      exact hy ((hp.axis hq i).mpr (by simpa using h))
    have := D.large
    simp only [D.card, Finset.card_compl, Fintype.card_fin] at h₁ h₂ ⊢
    omega

/-- Two indices on opposite sides determine an evaluation that kills their
factors but is strictly positive on any isolated pair on the axis. -/
private theorem avoid_two {a d : Fin n} (ha : 0 < D.Y y a) (hd : D.Y y d < 0)
    (e : E) (he : ∀ i ∈ D.pair e, D.Y y i = 0) :
    ∃ f, f ≠ e ∧ a ∉ D.pair f ∧ d ∉ D.pair f := by
  let z := D.u e
  have ha' : D.Y z a ≤ 0 := (D.normal e).le (fun h => ha.ne' (he a h))
  have hd' : D.Y z d ≤ 0 := (D.normal e).le (fun h => hd.ne (he d h))
  let t := D.Y y d * D.Y z a - D.Y y a * D.Y z d
  let x := (D.Y y a - D.Y y d) • z + (D.Y z d - D.Y z a) • y
  have ht : 0 ≤ t := sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le hd')
    (mul_nonneg_of_nonpos_of_nonpos hd.le ha'))
  have hx (j : Fin n) : D.Y x j =
      (D.Y y a - D.Y y d) * D.Y z j + (D.Y z d - D.Y z a) * D.Y y j := by
    simp [x, Y, add_dotProduct, smul_dotProduct]
  have pos (j : Fin n) (hj : j ∈ D.pair e) : t + D.Y x j ≠ 0 := by
    rw [hx, he j hj, mul_zero, add_zero]
    exact (add_pos_of_nonneg_of_pos ht
      (mul_pos (sub_pos.mpr (hd.trans ha)) ((D.normal e).pos hj))).ne'
  obtain ⟨f, hf, h⟩ := D.survives e t x pos
  refine ⟨f, hf, fun h' => h a h' ?_, fun h' => h d h' ?_⟩ <;> rw [hx] <;> unfold t <;> ring

/-- The reverse pencil cannot occur. Take the first index on each side
for the forward pencil. A product avoiding both would have to be on the
axis, hence could not belong to the forward pencil. -/
private theorem forward {r : E} (hp : D.Cuts y p) (hq : D.Cuts (-y) q)
    (hb : Basis₂ y (D.u r)) (hi : i ∈ D.pair r) (hy : D.Y y i ≠ 0)
    (e : E) (hep : e ≠ p) (heq : e ≠ q) : D.Pencil y (D.u r) e := by
  have split (f : E) (hfp : f ≠ p) (hfq : f ≠ q) :=
    D.pencils hb f hp hfp (fun h => hfq (h.unique hq))
  refine (split e hep heq).resolve_right fun hrev => ?_
  have he := D.reverse_pair hp hq hb hi hy hrev
  have axis (j : Fin n) (hj : j ∈ D.pair e) : D.Y y j = 0 := by
    rw [he, Finset.mem_compl, Finset.mem_union, not_or] at hj
    exact (hp.axis hq j).mpr (by simpa using hj.1)
  obtain ⟨a, ha, ca⟩ := D.cover hp (D.u r)
  obtain ⟨d, hd, cd⟩ := D.cover hq (D.u r)
  obtain ⟨f, hfe, hfa, hfd⟩ := D.avoid_two (hp.pos ha) (hq.neg hd) e axis
  have hf := (split f (fun h => hfa (h ▸ ha)) (fun h => hfd (h ▸ hd))).resolve_right
    (fun h => hfe (D.eq_of_sub (by rw [D.reverse_pair hp hq hb hi hy h, he])))
  have hfp := Finset.disjoint_left.mp (ca f hf hfa).symm
  have hfq := Finset.disjoint_left.mp (cd f hf.flip hfd).symm
  have hz (j : Fin n) (hj : j ∈ D.pair f) : D.Y y j = 0 :=
    (hp.axis hq j).mpr ⟨hfp hj, hfq hj⟩
  have hfr : f = r := D.eq_of_sub fun j hj => (D.normal r j).mp ((hf.axis (hz j hj)).mpr hj)
  exact hy (hz i (hfr ▸ hi))

/-- The forward pencil must pick up some index k on the axis. Choose b on
the positive side outside r. Setting the factors at k and b to zero leaves
both factors on the negative side strictly negative. -/
private theorem mixed {r : E} (hp : D.Cuts y p) (hq : D.Cuts (-y) q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hi : i ∈ D.pair r) (hip : i ∈ D.pair p) : False := by
  have hy := (hp.pos hip).ne'
  have hb : Basis₂ y (D.u r) := by
    by_contra h
    exact hrq (((hp.collinear (D.normal r) h).resolve_left hrp).unique hq)
  have forward := D.forward hp hq hb hi hy
  obtain ⟨s, hsp, hsq, hs⟩ := D.escape hp (hp.disjoint hq) (D.u r)
  have hs' := forward s hsp hsq
  obtain ⟨k, hk, hkp, hkq⟩ := hs hs'
  have hk₀ := (hp.axis hq k).mpr ⟨hkp, hkq⟩
  have hk' := (hs'.axis hk₀).mpr hk
  obtain ⟨b, hbp, hbr⟩ := D.outside hrp.symm
  have hb' := hp.pos hbp
  have hbr' := (D.normal r).le hbr
  let t := -(D.Y y b * D.Y (D.u r) k)
  let x := D.Y y b • D.u r + (D.Y (D.u r) k - D.Y (D.u r) b) • y
  have hx (j : Fin n) : t + D.Y x j =
      D.Y y b * (D.Y (D.u r) j - D.Y (D.u r) k) +
      (D.Y (D.u r) k - D.Y (D.u r) b) * D.Y y j := by
    simp only [x, t, Y, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hr := D.two (show k ≠ i from fun h => hkp (h ▸ hip)) ((D.normal r k).mp hk') hi
  have neg (j : Fin n) (hj : j ∈ D.pair q) : t + D.Y x j ≠ 0 := by
    have hjr : j ∉ D.pair r := by
      rw [hr, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hkq (h ▸ hj), fun h => Finset.disjoint_left.mp (hp.disjoint hq) hip (h ▸ hj)⟩
    rw [hx]
    exact (add_neg (mul_neg_of_pos_of_neg hb' (sub_neg.mpr (((D.normal r).le hjr).trans_lt hk')))
      (mul_neg_of_pos_of_neg (sub_pos.mpr (hbr'.trans_lt hk')) (hq.neg hj))).ne
  obtain ⟨f, hfq, hf⟩ := D.survives q _ _ neg
  have hfp : f ≠ p := by
    rintro rfl
    apply hf b hbp
    rw [hx]
    ring
  apply hf k (((forward f hfp hfq).axis hk₀).mp hk')
  rw [hx, hk₀]
  ring

include D in
private theorem contradiction (e : E) : False := by
  obtain ⟨y, p, q, hp, hq⟩ := D.opposite e
  obtain ⟨r, hrp, hrq, i, hi, hy⟩ := D.off_axis hp hq
  rcases lt_or_gt_of_ne hy with h | h
  · have hip := (hq i).mp (by rwa [D.Y_neg, neg_pos])
    exact D.mixed hq (by simpa using hp : D.Cuts (- -y) p) hrq hrp hi hip
  · exact D.mixed hp hq hrp hrq hi ((hp i).mp h)

end Diagram
end Planar

/-- Lemma 5.2. Half-planes are given by their normals `u`, and the products are
indexed by the pairs with `i < j`. -/
public theorem planar_independent {n : ℕ} (hn : 7 ≤ n) (w : Fin n → Vec 2)
    (hw : ∀ i, w i ≠ 0)
    (c : Fin n → Fin n → ℝ)
    (isolated : ∀ i j, c i j ≠ 0 → i < j ∧ ∃ u : Vec 2, ∀ k, 0 < u ⬝ᵥ w k ↔ k = i ∨ k = j)
    (rel : ∀ (t : ℝ) (x : Vec 2),
      ∑ i, ∑ j, c i j * ((t + w i ⬝ᵥ x) * (t + w j ⬝ᵥ x)) = 0) :
    ∀ i j, c i j = 0 := by
  classical
  let E := {e : Fin n × Fin n // c e.1 e.2 ≠ 0}
  have h (e : E) := isolated _ _ e.property
  choose u hu using fun e : E => (h e).2
  let D : Planar.Diagram n E := {
    large := hn
    w := w
    nonzero := hw
    a := fun e => e.val.1
    b := fun e => e.val.2
    lt := fun e => (h e).1
    inj := fun ha hb => Subtype.ext (Prod.ext ha hb)
    u := u
    sign := hu
    c := fun e => c e.val.1 e.val.2
    active := fun e => e.property
    rel := by
      intro t x
      let g (e : Fin n × Fin n) :=
        c e.1 e.2 * ((t + w e.1 ⬝ᵥ x) * (t + w e.2 ⬝ᵥ x))
      refine Eq.trans (Fintype.sum_of_injective (fun e : E => e.val) Subtype.val_injective
        _ g ?_ ?_) ?_
      · intro e he
        have hc : c e.1 e.2 = 0 := by
          by_contra hnz
          exact he ⟨⟨e, hnz⟩, rfl⟩
        simp [g, hc]
      · intro e
        simp only [g, dotProduct_comm x]
      · rw [Fintype.sum_prod_type]
        exact rel t x
  }
  intro i j
  by_contra hij
  exact D.contradiction ⟨(i, j), hij⟩

end StressFlex
