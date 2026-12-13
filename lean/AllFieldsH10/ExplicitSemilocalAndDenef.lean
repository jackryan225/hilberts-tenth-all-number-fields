import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Explicit Semilocal Quaternion Integrality and Denef's `ℤ ⊂ ℤ[ζ₃]`

Pure-Mathlib, zero-sorry, zero-custom-axiom formalization of the explicit Diophantine
building blocks eliminating external black boxes (Daans 2021 and Denef 1975):

1. **Elementary finite-field pigeonhole sumset lemmas** (`pigeonhole_sumset_univ`,
   `finite_field_binary_form_surjective`, `finite_field_nonsquare_div_nonsquare_isSquare`):
   for every finite field `F` of odd order `q ≥ 3`, the set
   `B_q = {t ∈ F | t = 2 ∨ t = -2 ∨ ¬ IsSquare (t^2 - 4)}` satisfies `2 * |B_q| = q + 3 > q`,
   whence `B_q + B_q = F` by pure pigeonhole (zero Cauchy–Davenport needed).
2. **Hensel square root lemma & residue field equivalence on `w.adicCompletion K`**:
   quadratic Newton iteration on `w.adicCompletion K` for any odd finite place `w` of any
   number field `K`, plus the ring isomorphism `(𝓞 K ⧸ w.asIdeal) ≃+* ResidueField (O_{K_w})`.
3. **Quaternion norm-form local integrality and completeness** (`quaternion_norm_local_integrality`,
   `quaternion_norm_local_integrality_of_anisotropic`, `lemma_M2_5_local_equivalence`):
   for any odd finite place `w` and ramified parameters `(a, b)`, the trace-of-norm-1 set
   `S_H = {t | ∃ y₁ y₂ y₃, t^2 - a y₁^2 - b y₂^2 + a b y₃^2 = 4}` is contained in `O_{K,w}`
   and satisfies `S_H(K_w) + S_H(K_w) = O_{K_w}` via `pigeonhole_sumset_univ`; furthermore
   the Lemma M2.5 equation `a X₂^2 + b X₃^2 - a b X₄^2 = b z^2 (4 + b z^2)` holds over `K_w`
   if and only if `z ∈ O_{K_w}`.
4. **Explicit 7-variable integer-coefficient polynomial system for `⋂_{w | p₀} O_{K,w}`**
   (`semilocal_seven_var_soundness`, `semilocal_weak_approx_split`,
   `semilocal_ring_explicit_seven_var`): unconditional soundness and Bézout weak-approximation
   splitting over any number field `K`, plus the full equivalence discharging Daans Prop 5.3
   for split odd primes `p₀`.
5. **Self-contained pure-Mathlib `ℤ ⊂ ℤ[ζ₃]` via `E^2 - 2 F^2 = 0`**
   (`eisenstein_pell_Z_diophantine`, `eisenstein_pell_Z_diophantine_mvPoly`):
   explicit single polynomial in 5 unknowns `(u, v, h, s, t)` defining `ℤ` in `ℤ[ζ₃]`
   via pure-integer norm descent on `X^2 - (a^2 - 1) Y^2 = 1`.
-/

namespace AllFieldsH10.ExplicitSemilocalAndDenef

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

/-! ## Section 1: Elementary Finite-Field Pigeonhole Sumset Lemmas -/

section FiniteFieldPigeonhole

/-- General pigeonhole sumset principle: if `S` is a subset of a finite additive group `G`
with `|G| < 2 * |S|`, then `S + S = G`. -/
theorem pigeonhole_sumset_of_card_gt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : Fintype.card G < 2 * S.card) (r : G) :
    ∃ x ∈ S, ∃ y ∈ S, x + y = r := by
  let T : Finset G := S.image (fun y => r - y)
  have hT_card : T.card = S.card :=
    Finset.card_image_of_injective S (fun y₁ y₂ h => by exact sub_right_inj.mp h)
  have h_union : (S ∪ T).card ≤ Fintype.card G := Finset.card_le_univ _
  have h_inter_pos : 0 < (S ∩ T).card := by
    have h_eq := Finset.card_union_add_card_inter S T
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h_inter_pos
  rw [Finset.mem_inter] at hx
  rcases hx with ⟨hxS, hxT⟩
  rw [Finset.mem_image] at hxT
  rcases hxT with ⟨y, hyS, hy_eq⟩
  exact ⟨x, hxS, y, hyS, by rw [← hy_eq, sub_add_cancel]⟩

/-- General pigeonhole sumset principle for two subsets `S₁, S₂` with `|G| < |S₁| + |S₂|`. -/
theorem pigeonhole_sumset_two_of_card_gt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S₁ S₂ : Finset G) (hS : Fintype.card G < S₁.card + S₂.card) (r : G) :
    ∃ x ∈ S₁, ∃ y ∈ S₂, x + y = r := by
  let T : Finset G := S₂.image (fun y => r - y)
  have hT_card : T.card = S₂.card :=
    Finset.card_image_of_injective S₂ (fun y₁ y₂ h => by exact sub_right_inj.mp h)
  have h_union : (S₁ ∪ T).card ≤ Fintype.card G := Finset.card_le_univ _
  have h_inter_pos : 0 < (S₁ ∩ T).card := by
    have h_eq := Finset.card_union_add_card_inter S₁ T
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h_inter_pos
  rw [Finset.mem_inter] at hx
  rcases hx with ⟨hxS₁, hxT⟩
  rw [Finset.mem_image] at hxT
  rcases hxT with ⟨y, hyS₂, hy_eq⟩
  exact ⟨x, hxS₁, y, hyS₂, by rw [← hy_eq, sub_add_cancel]⟩

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The set `A_q = {t ∈ F | ¬ IsSquare (t^2 - 4)}`. -/
noncomputable def A_q : Finset F :=
  by classical exact Finset.univ.filter (fun t : F => ¬ IsSquare (t ^ 2 - 4))

/-- The set `B_q = A_q ∪ {2, -2} = {t ∈ F | t = 2 ∨ t = -2 ∨ ¬ IsSquare (t^2 - 4)}`. -/
noncomputable def B_q : Finset F :=
  by classical exact Finset.univ.filter (fun t : F => t = 2 ∨ t = -2 ∨ ¬ IsSquare (t ^ 2 - 4))

/-- Complement of `B_q`: elements `t ∈ F` where `t^2 - 4` is a nonzero square. -/
noncomputable def C_sq : Finset F :=
  by classical exact Finset.univ.filter (fun t : F => t ^ 2 - 4 ≠ 0 ∧ IsSquare (t ^ 2 - 4))

lemma mem_A_q {t : F} : t ∈ A_q F ↔ ¬ IsSquare (t ^ 2 - 4) := by
  classical simp [A_q]

lemma mem_B_q {t : F} : t ∈ B_q F ↔ t = 2 ∨ t = -2 ∨ ¬ IsSquare (t ^ 2 - 4) := by
  classical simp [B_q]

lemma mem_C_sq {t : F} : t ∈ C_sq F ↔ t ^ 2 - 4 ≠ 0 ∧ IsSquare (t ^ 2 - 4) := by
  classical simp [C_sq]

lemma B_q_eq_sdiff_C_sq : B_q F = Finset.univ \ C_sq F := by
  ext t
  rw [mem_B_q, Finset.mem_sdiff, mem_C_sq]
  simp only [Finset.mem_univ, true_and, not_and_or, not_not]
  have hfac : t ^ 2 - 4 = (t - 2) * (t + 2) := by ring
  constructor
  · rintro (rfl | rfl | hns)
    · left; norm_num
    · left; norm_num
    · right; exact hns
  · rintro (h0 | hns)
    · rw [hfac, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact eq_neg_of_add_eq_zero_left h2
    · right; right; exact hns

/-- In a field of characteristic `≠ 2`, `1 ≠ -1`. -/
lemma one_ne_neg_one_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (1 : F) ≠ -1 := by
  intro h
  apply h2
  linear_combination h

/-- Exact fiber count for `C_sq`: `2 * |C_sq| = |F| - 3` whenever `(2 : F) ≠ 0`. -/
theorem card_C_sq (h2 : (2 : F) ≠ 0) : 2 * (C_sq F).card = Fintype.card F - 3 := by
  classical
  let U : Finset Fˣ := Finset.univ.filter (fun s : Fˣ => s ≠ 1 ∧ s ≠ -1)
  let f : Fˣ → F := fun s => (s : F) + (s⁻¹ : Fˣ)
  have h1_ne_neg1 : (1 : Fˣ) ≠ -1 := by
    intro h
    have hval : ((1 : Fˣ) : F) = ((-1 : Fˣ) : F) := congrArg Units.val h
    exact one_ne_neg_one_of_two_ne_zero h2 (by simpa using hval)
  have hU_card : U.card = Fintype.card F - 3 := by
    have hU_eq : U = Finset.univ \ ({(1 : Fˣ), (-1 : Fˣ)} : Finset Fˣ) := by
      ext s
      simp [U]
    rw [hU_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair h1_ne_neg1, Fintype.card_units]
    omega
  have hf_maps : ∀ s ∈ U, f s ∈ C_sq F := by
    intro s hs
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [mem_C_sq]
    have hsq : (f s) ^ 2 - 4 = ((s : F) - (s⁻¹ : Fˣ)) ^ 2 := by
      have hmul : (s : F) * (s⁻¹ : Fˣ) = 1 := Units.mul_inv s
      dsimp [f]
      linear_combination 4 * hmul
    refine ⟨?_, ⟨(s : F) - (s⁻¹ : Fˣ), by rw [hsq, sq]⟩⟩
    rw [hsq]
    intro h0
    have hdiff : (s : F) - (s⁻¹ : Fˣ) = 0 := eq_zero_of_pow_eq_zero h0
    have heq : (s : F) = (s⁻¹ : Fˣ) := sub_eq_zero.mp hdiff
    have hsq1 : (s : F) ^ 2 = 1 := by
      calc (s : F) ^ 2 = (s : F) * (s : F) := sq _
        _ = (s : F) * (s⁻¹ : Fˣ) := by rw [← heq]
        _ = 1 := Units.mul_inv s
    have hfac : ((s : F) - 1) * ((s : F) + 1) = 0 := by linear_combination hsq1
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exact hs.1 (Units.ext (sub_eq_zero.mp h1))
    · exact hs.2 (Units.ext (eq_neg_of_add_eq_zero_left h2'))
  have hfiber : ∀ t ∈ C_sq F, (U.filter (fun s => f s = t)).card = 2 := by
    intro t ht
    rw [mem_C_sq] at ht
    rcases ht with ⟨hne, ⟨y, hy⟩⟩
    have hy2 : y ^ 2 = t ^ 2 - 4 := by rw [sq, ← hy]
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hy2
      exact hne hy2.symm
    have hprod : (t + y) * (t - y) = 4 := by linear_combination -hy2
    have h4ne : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hty_ne : t + y ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact h4ne hprod.symm
    let s : Fˣ := Units.mk0 ((t + y) / 2) (div_ne_zero hty_ne h2)
    have hs_val : (s : F) = (t + y) / 2 := rfl
    have hs_inv_val : ((s⁻¹ : Fˣ) : F) = (t - y) / 2 := by
      have hmul : (s : F) * ((t - y) / 2) = 1 := by
        rw [hs_val]
        field_simp [h2]
        linear_combination hprod
      have hmul' : (s : F) * ((s⁻¹ : Fˣ) : F) = 1 := Units.mul_inv s
      exact mul_left_cancel₀ s.ne_zero (hmul'.trans hmul.symm)
    have hs_eq : f s = t := by
      dsimp [f]
      rw [hs_val, hs_inv_val]
      field_simp [h2]
      ring
    have hs_ne_inv : s ≠ s⁻¹ := by
      intro h
      have hval : (s : F) = ((s⁻¹ : Fˣ) : F) := congrArg Units.val h
      rw [hs_val, hs_inv_val] at hval
      have : 2 * y = 0 := by
        have h1 : t + y = t - y := by
          have := congrArg (· * 2) hval
          field_simp [h2] at this
          exact this
        linear_combination h1
      exact mul_ne_zero h2 hy0 this
    have hs_in_U : s ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro heq <;> apply hs_ne_inv <;> rw [heq] <;> simp
    have hsinv_in_U : s⁻¹ ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro heq <;> apply hs_ne_inv
      · rw [← inv_inv s, heq]; simp
      · rw [← inv_inv s, heq]; simp
    have hset : U.filter (fun u => f u = t) = {s, s⁻¹} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hfu⟩
        have hfeq : (u : F) + (u⁻¹ : Fˣ) = (s : F) + (s⁻¹ : Fˣ) := hfu.trans hs_eq.symm
        have hfac : ((u : F) - (s : F)) * ((u : F) - (s⁻¹ : Fˣ)) = 0 := by
          have hu : (u : F) * (u⁻¹ : Fˣ) = 1 := Units.mul_inv u
          have hs' : (s : F) * (s⁻¹ : Fˣ) = 1 := Units.mul_inv s
          linear_combination (u : F) * hfeq - hu + hs'
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · left; exact Units.ext (sub_eq_zero.mp h1)
        · right; exact Units.ext (sub_eq_zero.mp h2')
      · rintro (rfl | rfl)
        · exact ⟨hs_in_U, hs_eq⟩
        · refine ⟨hsinv_in_U, ?_⟩
          dsimp [f]
          rw [inv_inv, add_comm]
          exact hs_eq
    rw [hset, Finset.card_pair hs_ne_inv]
  have hsum := Finset.card_eq_sum_card_fiberwise hf_maps
  rw [Finset.sum_const_nat hfiber] at hsum
  omega

/-- Exact cardinality of `B_q`: `2 * |B_q| = |F| + 3` for every finite field of odd order. -/
theorem card_B_q (h2 : (2 : F) ≠ 0) : 2 * (B_q F).card = Fintype.card F + 3 := by
  have hC := card_C_sq F h2
  have hsub : C_sq F ⊆ Finset.univ := Finset.subset_univ _
  have hB : (B_q F).card = Fintype.card F - (C_sq F).card := by
    rw [B_q_eq_sdiff_C_sq, Finset.card_sdiff_of_subset hsub, Finset.card_univ]
  have hq3 : 3 ≤ Fintype.card F := by
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h0m1 : (0 : F) ≠ -1 := by intro h; exact zero_ne_one (neg_eq_zero.mp h.symm).symm
    have h1m1 : (1 : F) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2
    have hsub3 : ({0, 1, -1} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({0, 1, -1} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h1m1]
      simp [h01, h0m1]
    exact hcard3 ▸ Finset.card_le_card hsub3
  have hC_le : (C_sq F).card ≤ Fintype.card F := Finset.card_le_univ _
  omega

/-- Exact cardinality of `A_q`: `2 * |A_q| = |F| - 1` for every finite field of odd order. -/
theorem card_A_q (h2 : (2 : F) ≠ 0) : 2 * (A_q F).card = Fintype.card F - 1 := by
  have hB := card_B_q F h2
  have h2ne : (2 : F) ≠ -2 := by
    intro h
    apply h2
    have : (2 : F) * 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim id id
  have hB_eq : B_q F = A_q F ∪ ({2, -2} : Finset F) := by
    ext t
    simp [mem_B_q, mem_A_q]
  have hdisj : Disjoint (A_q F) ({2, -2} : Finset F) := by
    rw [Finset.disjoint_right]
    intro t ht
    rw [mem_A_q, not_not]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  rw [hB_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair h2ne] at hB
  omega

/-- **Elementary Finite-Field Pigeonhole Lemma (`pigeonhole_sumset_univ`)**:
Over any finite field `F` of odd characteristic, `B_q + B_q = F`, where
`B_q = {t ∈ F | t = 2 ∨ t = -2 ∨ ¬ IsSquare (t^2 - 4)}`. Zero Cauchy–Davenport needed! -/
theorem pigeonhole_sumset_univ (h2 : (2 : F) ≠ 0) (r : F) :
    ∃ b₁ ∈ B_q F, ∃ b₂ ∈ B_q F, b₁ + b₂ = r := by
  apply pigeonhole_sumset_of_card_gt (B_q F)
  have hB := card_B_q F h2
  omega

/-- In any finite field of odd order `q`, the set of squares has cardinality `(q + 1) / 2`. -/
theorem finite_field_card_squares (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.image (fun x : F => x ^ 2)).card = Fintype.card F + 1 := by
  classical
  set S : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  set S0 : Finset F := S.erase 0
  set U : Finset F := Finset.univ.erase 0
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num⟩
  have hS_card : S.card = S0.card + 1 := (Finset.card_erase_add_one h0S).symm
  have hmaps : ∀ x ∈ U, x ^ 2 ∈ S0 := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨pow_ne_zero 2 hx.1, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hfib : ∀ y ∈ S0, (U.filter (fun x => x ^ 2 = y)).card = 2 := by
    intro y hy
    rw [Finset.mem_erase] at hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy.2
    have hx0 : x ≠ 0 := by intro h; exact hy.1 (by simp [h])
    have hxne : x ≠ -x := by
      intro h
      have : 2 * x = 0 := by linear_combination h
      exact mul_ne_zero h2 hx0 this
    have hset : U.filter (fun z => z ^ 2 = x ^ 2) = {x, -x} := by
      ext z
      simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsq⟩
        have hfac : (z - x) * (z + x) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2'
      · rintro (rfl | rfl)
        · exact ⟨hx0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hx0, by ring⟩
    rw [hset, Finset.card_pair hxne]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_const_nat hfib] at hsum
  have hU_card : U.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Over any finite field `F` of odd order and any `a ≠ 0`, the binary form `y^2 - a * z^2`
represents every element of `F` (by pigeonhole on squares). -/
theorem finite_field_binary_form_surjective (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) (c : F) :
    ∃ y z : F, y ^ 2 - a * z ^ 2 = c := by
  classical
  set Sq : Finset F := Finset.univ.image (fun x : F => x ^ 2) with hSq_def
  set S₂ : Finset F := Sq.image (fun x => -a * x)
  have hS₂_card : S₂.card = Sq.card :=
    Finset.card_image_of_injective Sq (fun x₁ x₂ h => mul_left_cancel₀ (neg_ne_zero.mpr ha) h)
  have hcard : Fintype.card F < Sq.card + S₂.card := by
    rw [hS₂_card]
    have h : 2 * Sq.card = Fintype.card F + 1 := by rw [hSq_def]; exact finite_field_card_squares F h2
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := pigeonhole_sumset_two_of_card_gt Sq S₂ hcard c
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨y, z, by linear_combination huv⟩

/-- In any finite field of odd order, the quotient of two nonzero non-squares is a square. -/
theorem finite_field_nonsquare_div_nonsquare_isSquare (h2 : (2 : F) ≠ 0)
    {a u : F} (ha0 : a ≠ 0) (hu0 : u ≠ 0) (ha : ¬ IsSquare a) (hu : ¬ IsSquare u) :
    IsSquare (u / a) := by
  classical
  set Sq : Finset F := Finset.univ.image (fun x : F => x ^ 2) with hSq_def
  set Sq0 : Finset F := Sq.erase 0 with hSq0_def
  set Coset : Finset F := Sq0.image (fun x => a * x)
  have h0in : (0 : F) ∈ Sq :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num⟩
  have hSq0_card : 2 * Sq0.card = Fintype.card F - 1 := by
    have h : 2 * Sq.card = Fintype.card F + 1 := by rw [hSq_def]; exact finite_field_card_squares F h2
    have he : Sq0.card + 1 = Sq.card := by rw [hSq0_def]; exact Finset.card_erase_add_one h0in
    omega
  have hCoset_card : Coset.card = Sq0.card :=
    Finset.card_image_of_injective Sq0 (fun x₁ x₂ h => mul_left_cancel₀ ha0 h)
  have hdisj : Disjoint Sq0 Coset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_erase] at hx1
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx1.2
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx2
    rw [Finset.mem_erase] at hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz.2
    have hw0 : w ≠ 0 := by intro h; exact hz.1 (by simp [h])
    apply ha
    refine ⟨y / w, ?_⟩
    have hsq : a * w ^ 2 = y ^ 2 := hzx
    field_simp [hw0]
    linear_combination hsq
  have hsub : Sq0 ∪ Coset ⊆ Finset.univ.erase 0 := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2'
    · exact (Finset.mem_erase.mp h1).1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2'
      exact mul_ne_zero ha0 (Finset.mem_erase.mp hz).1
  have heq : Sq0 ∪ Coset = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hdisj, hCoset_card,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  have hu_mem : u ∈ Sq0 ∪ Coset := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩
  rw [Finset.mem_union] at hu_mem
  rcases hu_mem with hu_sq | hu_coset
  · exfalso
    rw [Finset.mem_erase] at hu_sq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu_sq.2
    exact hu ⟨x, sq x⟩
  · obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hu_coset
    rw [Finset.mem_erase] at hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz.2
    refine ⟨x, ?_⟩
    rw [← hza]
    field_simp [ha0]

end FiniteFieldPigeonhole

/-! ## Section 2: Hensel's Square Root Lemma and Residue Field Equivalence on `w.adicCompletion K` -/

section HenselAndResidue

variable {K : Type*} [Field K] [NumberField K]

lemma valued_algebraMap_eq (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : K) :
    Valued.v (algebraMap K (w.adicCompletion K) x) = w.valuation K x :=
  valuedAdicCompletion_eq_valuation' w x

lemma valued_two_eq (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h2 : w.valuation K 2 = 1) :
    Valued.v (2 : w.adicCompletion K) = 1 := by
  have h := valued_algebraMap_eq w (2 : K)
  rw [map_ofNat] at h
  exact h.trans h2

lemma withZero_toAdd_lt_zero_of_lt_one {k : Multiplicative ℤ} (hk : (k : ℤᵐ⁰) < (1 : ℤᵐ⁰)) :
    Multiplicative.toAdd k < 0 := by
  have h1 : k < (1 : Multiplicative ℤ) := WithZero.coe_lt_coe.mp (by simpa [WithZero.coe_one] using hk)
  exact h1

lemma withZero_zero_lt_toAdd_of_one_lt {k : Multiplicative ℤ} (hk : (1 : ℤᵐ⁰) < (k : ℤᵐ⁰)) :
    0 < Multiplicative.toAdd k := by
  have h1 : (1 : Multiplicative ℤ) < k := WithZero.coe_lt_coe.mp (by simpa [WithZero.coe_one] using hk)
  exact h1

lemma withZero_one_lt_sq_of_one_lt {x : ℤᵐ⁰} (hx : 1 < x) : 1 < x ^ 2 := by
  rw [sq]
  calc (1 : ℤᵐ⁰) < x := hx
    _ = x * 1 := (mul_one x).symm
    _ ≤ x * x := mul_le_mul_of_nonneg_left hx.le zero_le

lemma withZero_one_div_lt_one_of_one_lt {x : ℤᵐ⁰} (hx : 1 < x) : 1 / x < 1 := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; exact not_lt_of_ge zero_le hx
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hx0
  rw [← hk] at hx ⊢
  have hpos : 0 < Multiplicative.toAdd k := withZero_zero_lt_toAdd_of_one_lt hx
  rw [one_div, ← WithZero.coe_inv, ← WithZero.coe_one, WithZero.coe_lt_coe]
  change Multiplicative.toAdd k⁻¹ < 0
  rw [toAdd_inv]
  omega

/-- Newton sequence `x₀ = 1`, `x_{n+1} = (x_n + u / x_n) / 2` in any field. -/
noncomputable def sqrtNewtonSeq {L : Type*} [Field L] (u : L) : ℕ → L
  | 0 => 1
  | n + 1 => (sqrtNewtonSeq u n + u / sqrtNewtonSeq u n) / 2

/-- Valuation invariants for `sqrtNewtonSeq u n` in `w.adicCompletion K`. -/
lemma sqrtNewtonSeq_invariants (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h2 : w.valuation K 2 = 1) (u : w.adicCompletion K)
    (hu : Valued.v (u - 1) < 1) :
    ∀ n : ℕ,
      Valued.v (sqrtNewtonSeq u n - 1) ≤ Valued.v (u - 1) ∧
      Valued.v (sqrtNewtonSeq u n) = 1 ∧
      Valued.v (sqrtNewtonSeq u n ^ 2 - u) ≤ Valued.v (u - 1) ^ (2 ^ n) := by
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w h2
  have h2ne : (2 : w.adicCompletion K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv2; exact zero_ne_one hv2
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [sqrtNewtonSeq]
    · simp [sqrtNewtonSeq]
    · simp only [sqrtNewtonSeq, one_pow, pow_zero, pow_one]
      rw [show (1 : w.adicCompletion K) - u = -(u - 1) by ring, Valuation.map_neg]
  | succ n ih =>
    rcases ih with ⟨hsub, hvx, hres⟩
    set x := sqrtNewtonSeq u n
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hv2x : Valued.v (2 * x) = 1 := by rw [map_mul, hv2, hvx, mul_one]
    have hstep : sqrtNewtonSeq u (n + 1) - x = -(x ^ 2 - u) / (2 * x) := by
      change (x + u / x) / 2 - x = -(x ^ 2 - u) / (2 * x)
      field_simp [h2ne, hx0]
      ring
    have hnext_res : sqrtNewtonSeq u (n + 1) ^ 2 - u = ((x ^ 2 - u) / (2 * x)) ^ 2 := by
      change ((x + u / x) / 2) ^ 2 - u = ((x ^ 2 - u) / (2 * x)) ^ 2
      field_simp [h2ne, hx0]
      ring
    have hv_step : Valued.v (sqrtNewtonSeq u (n + 1) - x) ≤ Valued.v (u - 1) ^ (2 ^ n) := by
      rw [hstep, map_div₀, Valuation.map_neg, hv2x, div_one]
      exact hres
    have hpow_le : Valued.v (u - 1) ^ (2 ^ n) ≤ Valued.v (u - 1) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simpa using pow_le_pow_right_of_le_one' hu.le h1
    have hnext_sub : Valued.v (sqrtNewtonSeq u (n + 1) - 1) ≤ Valued.v (u - 1) := by
      rw [show sqrtNewtonSeq u (n + 1) - 1 = (sqrtNewtonSeq u (n + 1) - x) + (x - 1) by ring]
      exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans hv_step hpow_le) hsub)
    have hnext_v : Valued.v (sqrtNewtonSeq u (n + 1)) = 1 := by
      have hlt : Valued.v (sqrtNewtonSeq u (n + 1) - 1) < Valued.v (1 : w.adicCompletion K) := by
        rw [map_one]
        exact lt_of_le_of_lt hnext_sub hu
      rw [show sqrtNewtonSeq u (n + 1) = 1 + (sqrtNewtonSeq u (n + 1) - 1) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have hnext_res_v :
        Valued.v (sqrtNewtonSeq u (n + 1) ^ 2 - u) ≤ Valued.v (u - 1) ^ (2 ^ (n + 1)) := by
      rw [hnext_res, map_pow, map_div₀, hv2x, div_one]
      have hpow2 : Valued.v (u - 1) ^ (2 ^ (n + 1)) = (Valued.v (u - 1) ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, Nat.pow_succ]
      rw [hpow2]
      exact pow_le_pow_left' hres 2
    exact ⟨hnext_sub, hnext_v, hnext_res_v⟩

/-- **Hensel's Square Root Lemma on `w.adicCompletion K`**:
At any odd finite place `w` (`w.valuation K 2 = 1`) of any number field `K`, every element
`u ∈ K_w` with `v_w(u - 1) < 1` is a square `s^2` with `v_w(s - 1) < 1`. -/
theorem adicCompletion_isSquare_of_sub_one_lt_one
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h2 : w.valuation K 2 = 1) (u : w.adicCompletion K)
    (hu : Valued.v (u - 1) < 1) :
    ∃ s : w.adicCompletion K, s ^ 2 = u ∧ Valued.v (s - 1) < 1 := by
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w h2
  have h2ne : (2 : w.adicCompletion K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv2; exact zero_ne_one hv2
  have hinv := sqrtNewtonSeq_invariants w h2 u hu
  have hpow_tendsto : ∀ γ : ℤᵐ⁰, γ ≠ 0 → ∃ N : ℕ, Valued.v (u - 1) ^ (2 ^ N) < γ := by
    intro γ hγ
    by_cases hu0 : Valued.v (u - 1) = 0
    · refine ⟨1, ?_⟩
      rw [hu0, zero_pow (by norm_num)]
      exact WithZero.pos_iff_ne_zero.mpr hγ
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hu0
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hγ
      have hk_neg : Multiplicative.toAdd k < 0 := withZero_toAdd_lt_zero_of_lt_one (by rwa [hk])
      set a : ℤ := Multiplicative.toAdd k
      set b : ℤ := Multiplicative.toAdd m
      have ha_le : a ≤ -1 := by omega
      let N : ℕ := (max 0 (-b)).toNat + 1
      refine ⟨N, ?_⟩
      rw [← hk, ← hm]
      have hpow_eq : ((k : ℤᵐ⁰) ^ (2 ^ N)) = ((k ^ (2 ^ N) : Multiplicative ℤ) : ℤᵐ⁰) :=
        (WithZero.coe_pow k (2 ^ N)).symm
      rw [hpow_eq, WithZero.coe_lt_coe]
      change Multiplicative.toAdd (k ^ (2 ^ N)) < Multiplicative.toAdd m
      rw [toAdd_pow, nsmul_eq_mul]
      change (2 ^ N : ℤ) * a < b
      have h2N : (N : ℤ) < (2 ^ N : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
      have hNge : -b < (N : ℤ) := by
        dsimp [N]
        have hle : -b ≤ max 0 (-b) := le_max_right 0 (-b)
        have h0 : 0 ≤ max 0 (-b) := le_max_left 0 (-b)
        omega
      nlinarith
  have hstep_le : ∀ n : ℕ,
      Valued.v (sqrtNewtonSeq u (n + 1) - sqrtNewtonSeq u n) ≤ Valued.v (u - 1) ^ (2 ^ n) := by
    intro n
    rcases hinv n with ⟨_, hvx, hres⟩
    have hx0 : sqrtNewtonSeq u n ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hv2x : Valued.v (2 * sqrtNewtonSeq u n) = 1 := by rw [map_mul, hv2, hvx, mul_one]
    have hstep : sqrtNewtonSeq u (n + 1) - sqrtNewtonSeq u n =
        -(sqrtNewtonSeq u n ^ 2 - u) / (2 * sqrtNewtonSeq u n) := by
      change (sqrtNewtonSeq u n + u / sqrtNewtonSeq u n) / 2 - sqrtNewtonSeq u n =
        -(sqrtNewtonSeq u n ^ 2 - u) / (2 * sqrtNewtonSeq u n)
      field_simp [h2ne, hx0]
      ring
    rw [hstep, map_div₀, Valuation.map_neg, hv2x, div_one]
    exact hres
  have hdiff_le : ∀ m n : ℕ, n ≤ m →
      Valued.v (sqrtNewtonSeq u m - sqrtNewtonSeq u n) ≤ Valued.v (u - 1) ^ (2 ^ n) := by
    intro m n hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      rw [show sqrtNewtonSeq u (k + 1) - sqrtNewtonSeq u n =
        (sqrtNewtonSeq u (k + 1) - sqrtNewtonSeq u k) +
        (sqrtNewtonSeq u k - sqrtNewtonSeq u n) by ring]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ih)
      refine le_trans (hstep_le k) ?_
      exact pow_le_pow_right_of_le_one' hu.le (Nat.pow_le_pow_right (by norm_num) hnk)
  have hcauchy : CauchySeq (sqrtNewtonSeq u) := by
    rw [CauchySeq, Valued.cauchy_iff]
    refine ⟨Filter.map_neBot, fun γ => ?_⟩
    have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      simp
    obtain ⟨N, hN⟩ := hpow_tendsto _ hγ0
    refine ⟨sqrtNewtonSeq u '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
    rintro x ⟨n, hn, rfl⟩ y ⟨m, hm, rfl⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt
        (le_trans (hdiff_le m n hnm)
          (pow_le_pow_right_of_le_one' hu.le (Nat.pow_le_pow_right (by norm_num) hn))) hN
    · rw [← neg_sub, Valuation.map_neg]
      exact lt_of_le_of_lt
        (le_trans (hdiff_le n m hmn)
          (pow_le_pow_right_of_le_one' hu.le (Nat.pow_le_pow_right (by norm_num) hm))) hN
  obtain ⟨s, hs⟩ := CompleteSpace.complete hcauchy
  have hres_tendsto : Filter.Tendsto (fun n => sqrtNewtonSeq u n ^ 2 - u) Filter.atTop (nhds 0) := by
    rw [Filter.tendsto_def]
    intro S hS
    obtain ⟨γ, hγS⟩ := Valued.mem_nhds_zero.mp hS
    have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      simp
    obtain ⟨N, hN⟩ := hpow_tendsto _ hγ0
    rw [Filter.mem_atTop_sets]
    refine ⟨N, fun n hn => hγS ?_⟩
    change Valued.v.restrict (sqrtNewtonSeq u n ^ 2 - u) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt
      (le_trans (hinv n).2.2
        (pow_le_pow_right_of_le_one' hu.le (Nat.pow_le_pow_right (by norm_num) hn))) hN
  have hcont : Filter.Tendsto (fun n => sqrtNewtonSeq u n ^ 2 - u) Filter.atTop (nhds (s ^ 2 - u)) := by
    have h1 : Filter.Tendsto (fun n => sqrtNewtonSeq u n ^ 2) Filter.atTop (nhds (s ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp hs
    simpa using h1.sub tendsto_const_nhds
  have hsq : s ^ 2 = u := sub_eq_zero.mp (tendsto_nhds_unique hcont hres_tendsto)
  have hs_sub : Valued.v (s - 1) < 1 := by
    have hball_eq : {y : w.adicCompletion K | Valued.v y < (1 : ℤᵐ⁰)} =
        {y : w.adicCompletion K | Valued.v.restrict y < 1} := by
      ext y
      simp [Valuation.restrict_lt_iff_lt_embedding]
    have hclosed : IsClosed {x : w.adicCompletion K | Valued.v (x - 1) < (1 : ℤᵐ⁰)} := by
      have : {x : w.adicCompletion K | Valued.v (x - 1) < (1 : ℤᵐ⁰)} =
          (fun x => x - 1) ⁻¹' {y : w.adicCompletion K | Valued.v.restrict y < 1} := by
        rw [← hball_eq]; rfl
      rw [this]
      exact (Valued.isClosed_ball (w.adicCompletion K) 1).preimage (continuous_sub_right 1)
    exact hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall (fun n =>
      lt_of_le_of_lt (hinv n).1 hu))
  exact ⟨s, hsq, hs_sub⟩

lemma mem_maximalIdeal_adicCompletionIntegers_iff
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : w.adicCompletionIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) ↔
      Valued.v (x : w.adicCompletion K) < 1 :=
  Valuation.mem_maximalIdeal_iff (v := Valued.v)

/-- Canonical ring homomorphism from `𝓞 K ⧸ w.asIdeal` to
`IsLocalRing.ResidueField (w.adicCompletionIntegers K)`. -/
noncomputable def adicCompletion_residueHom
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (NumberField.RingOfIntegers K ⧸ w.asIdeal) →+*
      IsLocalRing.ResidueField (w.adicCompletionIntegers K) :=
  Ideal.Quotient.lift w.asIdeal
    ((IsLocalRing.residue (w.adicCompletionIntegers K)).comp
      (algebraMap (NumberField.RingOfIntegers K) (w.adicCompletionIntegers K)))
    (fun r hr => by
      change IsLocalRing.residue (w.adicCompletionIntegers K)
        (algebraMap (NumberField.RingOfIntegers K) (w.adicCompletionIntegers K) r) = 0
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
      change Valued.v (algebraMap K (w.adicCompletion K)
        (algebraMap (NumberField.RingOfIntegers K) K r)) < 1
      rw [valued_algebraMap_eq, valuation_of_algebraMap]
      exact (w.intValuation_lt_one_iff_mem r).mpr hr)

lemma adicCompletion_residueHom_bijective
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Function.Bijective (adicCompletion_residueHom w) := by
  let R := NumberField.RingOfIntegers K
  let O := w.adicCompletionIntegers K
  have hker : ∀ r : R, r ∈ w.asIdeal ↔
      IsLocalRing.residue O (algebraMap R O r) = 0 := by
    intro r
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
    change r ∈ w.asIdeal ↔ Valued.v (algebraMap K (w.adicCompletion K) (algebraMap R K r)) < 1
    rw [valued_algebraMap_eq, valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem r).symm
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hker r).mpr hx
  · intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hball_eq : {z : w.adicCompletion K | Valued.v z < (1 : ℤᵐ⁰)} =
        {z : w.adicCompletion K | Valued.v.restrict z < 1} := by
      ext z
      simp [Valuation.restrict_lt_iff_lt_embedding]
    have hopen : IsOpen {z : w.adicCompletion K |
        Valued.v (z - (x : w.adicCompletion K)) < (1 : ℤᵐ⁰)} := by
      have : {z : w.adicCompletion K |
          Valued.v (z - (x : w.adicCompletion K)) < (1 : ℤᵐ⁰)} =
          (fun z => z - (x : w.adicCompletion K)) ⁻¹'
            {z : w.adicCompletion K | Valued.v.restrict z < 1} := by
        rw [← hball_eq]; rfl
      rw [this]
      exact (Valued.isOpen_ball (w.adicCompletion K) 1).preimage (continuous_sub_right _)
    obtain ⟨k, hk⟩ := (w.denseRange_algebraMap K).exists_mem_open hopen ⟨x, by simp⟩
    have hkx : Valued.v (algebraMap K (w.adicCompletion K) k - (x : w.adicCompletion K)) < 1 := hk
    have hkv : w.valuation K k ≤ 1 := by
      have hx1 : Valued.v (x : w.adicCompletion K) ≤ 1 := x.2
      have hk1 : Valued.v (algebraMap K (w.adicCompletion K) k) ≤ 1 := by
        rw [show algebraMap K (w.adicCompletion K) k =
          (algebraMap K (w.adicCompletion K) k - (x : w.adicCompletion K)) +
            (x : w.adicCompletion K) by ring]
        exact le_trans (Valuation.map_add _ _ _) (max_le hkx.le hx1)
      rwa [valued_algebraMap_eq] at hk1
    have hk_mem : k ∈ valuationSubringAtPrime K w := by
      rw [valuationSubringAtPrime_eq_valuationSubring]
      exact hkv
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj w.asIdeal.primeCompl
      (⟨k, hk_mem⟩ : valuationSubringAtPrime K w)
    have hrsK : k * algebraMap R K s = algebraMap R K r := by
      have := congrArg Subtype.val hrs
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply R (valuationSubringAtPrime K w) K]
        using this
    have hs_not : (s : R) ∉ w.asIdeal := s.2
    have hsmk_ne : Ideal.Quotient.mk w.asIdeal (s : R) ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let _ : Field (R ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let q : R ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal r / Ideal.Quotient.mk w.asIdeal (s : R)
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk w.asIdeal t, ?_⟩
    have hst : (t * (s : R) - r : R) ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht]
      change (Ideal.Quotient.mk w.asIdeal r / Ideal.Quotient.mk w.asIdeal (s : R)) *
        Ideal.Quotient.mk w.asIdeal (s : R) - Ideal.Quotient.mk w.asIdeal r = 0
      rw [div_mul_cancel₀ _ hsmk_ne, sub_self]
    have hval_s : w.valuation K (algebraMap R K s) = 1 := by
      rw [valuation_of_algebraMap]
      exact (w.intValuation_eq_one_iff).mpr hs_not
    have hkt : w.valuation K (algebraMap R K t - k) < 1 := by
      have hmul : (algebraMap R K t - k) * algebraMap R K s =
          algebraMap R K (t * (s : R) - r) := by
        rw [sub_mul, hrsK, map_sub, map_mul]
      have h1 : w.valuation K ((algebraMap R K t - k) * algebraMap R K s) < 1 := by
        rw [hmul, valuation_of_algebraMap]
        exact (w.intValuation_lt_one_iff_mem _).mpr hst
      rwa [map_mul, hval_s, mul_one] at h1
    have htx : Valued.v (algebraMap K (w.adicCompletion K) (algebraMap R K t) -
        (x : w.adicCompletion K)) < 1 := by
      rw [show algebraMap K (w.adicCompletion K) (algebraMap R K t) - (x : w.adicCompletion K) =
        (algebraMap K (w.adicCompletion K) (algebraMap R K t - k)) +
          (algebraMap K (w.adicCompletion K) k - (x : w.adicCompletion K)) by
            rw [map_sub]; ring]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hkx)
      rwa [valued_algebraMap_eq]
    change IsLocalRing.residue O (algebraMap R O t) = IsLocalRing.residue O x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_adicCompletionIntegers_iff]
    exact htx

/-- Canonical ring isomorphism between the finite residue field `𝓞 K ⧸ w.asIdeal` and
`IsLocalRing.ResidueField (w.adicCompletionIntegers K)`. -/
noncomputable def adicCompletion_residueEquiv
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (NumberField.RingOfIntegers K ⧸ w.asIdeal) ≃+*
      IsLocalRing.ResidueField (w.adicCompletionIntegers K) :=
  RingEquiv.ofBijective (adicCompletion_residueHom w) (adicCompletion_residueHom_bijective w)

lemma adicCompletion_residueEquiv_apply
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (r : NumberField.RingOfIntegers K) :
    adicCompletion_residueEquiv w (Ideal.Quotient.mk w.asIdeal r) =
      IsLocalRing.residue (w.adicCompletionIntegers K)
        (algebraMap (NumberField.RingOfIntegers K) (w.adicCompletionIntegers K) r) :=
  rfl

/-- The residue field of `w.adicCompletionIntegers K` is finite. -/
noncomputable instance instFiniteResidueFieldAdicCompletion
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) :=
  Finite.of_equiv _ (adicCompletion_residueEquiv w).toEquiv

/-- Oddness of `w` (`w.valuation K 2 = 1`) implies `(2 : ResidueField O_{K_w}) ≠ 0`. -/
lemma residue_two_ne_zero_of_val_two_eq_one
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (h2 : w.valuation K 2 = 1) :
    (2 : IsLocalRing.ResidueField (w.adicCompletionIntegers K)) ≠ 0 := by
  intro h0
  have h2' : IsLocalRing.residue (w.adicCompletionIntegers K) (2 : w.adicCompletionIntegers K) = 0 := by
    simpa [map_ofNat] using h0
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at h2'
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w h2
  exact lt_irrefl (1 : ℤᵐ⁰) (hv2 ▸ h2')

/-- Lifting a unit square in the residue field of `O_{K_w}` to a square in `K_w` via Hensel. -/
lemma adicCompletion_isSquare_of_residue_isSquare
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (h2 : w.valuation K 2 = 1)
    {u : w.adicCompletionIntegers K} (hu_unit : Valued.v (u : w.adicCompletion K) = 1)
    (hsq : IsSquare (IsLocalRing.residue (w.adicCompletionIntegers K) u)) :
    IsSquare (u : w.adicCompletion K) := by
  obtain ⟨rbar, hrbar⟩ := hsq
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
  have hsub : IsLocalRing.residue (w.adicCompletionIntegers K) (u - r * r) = 0 := by
    rw [map_sub, map_mul, hrbar, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hsub
  have hvr : Valued.v (r : w.adicCompletion K) = 1 := by
    have hrle : Valued.v (r : w.adicCompletion K) ≤ 1 := r.2
    have hnotlt : ¬ Valued.v (r : w.adicCompletion K) < 1 := by
      intro hlt
      have hrr : Valued.v ((r : w.adicCompletion K) * r) < 1 := by
        rw [map_mul]
        calc Valued.v (r : w.adicCompletion K) * Valued.v (r : w.adicCompletion K)
            ≤ Valued.v (r : w.adicCompletion K) * 1 :=
              mul_le_mul_of_nonneg_left hrle zero_le
          _ = Valued.v (r : w.adicCompletion K) := mul_one _
          _ < 1 := hlt
      have hu1 : Valued.v (u : w.adicCompletion K) < 1 := by
        rw [show (u : w.adicCompletion K) = ((u : w.adicCompletion K) - r * r) + r * r by ring]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hsub hrr)
      exact lt_irrefl _ (hu_unit ▸ hu1)
    exact le_antisymm hrle (not_lt.mp hnotlt)
  have hr0 : (r : w.adicCompletion K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvr; exact zero_ne_one hvr
  have hdiv_lt : Valued.v ((u : w.adicCompletion K) / (r : w.adicCompletion K) ^ 2 - 1) < 1 := by
    have heq : (u : w.adicCompletion K) / (r : w.adicCompletion K) ^ 2 - 1 =
        ((u : w.adicCompletion K) - r * r) / (r : w.adicCompletion K) ^ 2 := by
      field_simp [hr0]
    rw [heq, map_div₀, map_pow, hvr, one_pow, div_one]
    exact hsub
  obtain ⟨s, hs, _⟩ := adicCompletion_isSquare_of_sub_one_lt_one w h2 _ hdiv_lt
  refine ⟨(r : w.adicCompletion K) * s, ?_⟩
  have : ((r : w.adicCompletion K) * s) ^ 2 = (r : w.adicCompletion K) ^ 2 * s ^ 2 := by ring
  rw [← sq, this, hs]
  field_simp [hr0]

end HenselAndResidue

/-! ## Section 3: Quaternion Norm-Form Local Integrality & Completeness -/

section QuaternionLocalIntegrality

/-- The reduced norm form `x₁² - a x₂² - b x₃² + a b x₄²` of the quaternion algebra `(a, b)`. -/
def quatNorm {F : Type*} [CommRing F] (a b x₁ x₂ x₃ x₄ : F) : F :=
  x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2

/-- The pure ternary quaternion form `a y₁² + b y₂² - a b y₃²`. -/
def pureQuatForm {F : Type*} [CommRing F] (a b y₁ y₂ y₃ : F) : F :=
  a * y₁ ^ 2 + b * y₂ ^ 2 - a * b * y₃ ^ 2

/-- Anisotropy of the quaternion norm form `quatNorm a b` over a ring/field `F`
(equivalently, `(a, b)_F` is a division algebra). -/
def IsAnisotropicQuatNorm {F : Type*} [CommRing F] (a b : F) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : F, quatNorm a b x₁ x₂ x₃ x₄ = 0 →
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0

/-- The trace-of-norm-1 set `S_H(F) = {t ∈ F | ∃ y₁ y₂ y₃, t² - a y₁² - b y₂² + a b y₃² = 4}`. -/
def quatTraceSet {F : Type*} [CommRing F] (a b : F) : Set F :=
  {t : F | ∃ y₁ y₂ y₃ : F, t ^ 2 - a * y₁ ^ 2 - b * y₂ ^ 2 + a * b * y₃ ^ 2 = 4}

lemma mem_quatTraceSet_iff_pure {F : Type*} [CommRing F] {a b t : F} :
    t ∈ quatTraceSet a b ↔ ∃ y₁ y₂ y₃ : F, pureQuatForm a b y₁ y₂ y₃ = t ^ 2 - 4 := by
  simp only [quatTraceSet, Set.mem_ofPred_eq, pureQuatForm]
  constructor <;> rintro ⟨y₁, y₂, y₃, h⟩ <;> exact ⟨y₁, y₂, y₃, by linear_combination -h⟩

/-- Purely algebraic consequence of anisotropy: every `t ∈ S_H(L)` satisfies
`t = 2 ∨ t = -2 ∨ ¬ IsSquare (t² - 4)`. -/
theorem quatTraceSet_not_nonzero_square_of_anisotropic {L : Type*} [Field L] {a b t : L}
    (haniso : IsAnisotropicQuatNorm a b) (ht : t ∈ quatTraceSet a b) :
    t = 2 ∨ t = -2 ∨ ¬ IsSquare (t ^ 2 - 4) := by
  by_cases h0 : t ^ 2 - 4 = 0
  · have hfac : (t - 2) * (t + 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; left; exact eq_neg_of_add_eq_zero_left h2
  · right; right
    rintro ⟨r, hr⟩
    obtain ⟨y₁, y₂, y₃, hy⟩ := (mem_quatTraceSet_iff_pure).mp ht
    have hq : quatNorm a b r y₁ y₂ y₃ = 0 := by
      unfold quatNorm pureQuatForm at *
      linear_combination -hr - hy
    have hr0 : r = 0 := (haniso r y₁ y₂ y₃ hq).1
    rw [hr0, mul_zero] at hr
    exact h0 hr

variable {K : Type*} [Field K] [NumberField K]

/-- **Soundness from pure anisotropy over `K_w`** (`quaternion_norm_local_integrality_of_anisotropic`):
If `w` is an odd finite place and `(a, b)` is ramified at `w` (anisotropic norm form over `K_w`),
then every `t ∈ S_H(K_w)` lies in `O_{K_w}`. -/
theorem quaternion_norm_local_integrality_of_anisotropic
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h2 : w.valuation K 2 = 1) {a b : w.adicCompletion K}
    (haniso : IsAnisotropicQuatNorm a b) {t : w.adicCompletion K}
    (ht : t ∈ quatTraceSet a b) :
    Valued.v t ≤ 1 := by
  by_contra hgt
  rw [not_le] at hgt
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w h2
  have hv4 : Valued.v (4 : w.adicCompletion K) = 1 := by
    rw [show (4 : w.adicCompletion K) = 2 * 2 by norm_num, map_mul, hv2, mul_one]
  have h1_lt_t2 : (1 : ℤᵐ⁰) < Valued.v (t ^ 2) := by
    rw [map_pow]
    exact withZero_one_lt_sq_of_one_lt hgt
  have hsub_lt : Valued.v ((1 - 4 / t ^ 2) - 1) < 1 := by
    rw [show (1 - 4 / t ^ 2) - 1 = -(4 / t ^ 2) by ring, Valuation.map_neg, map_div₀, hv4]
    exact withZero_one_div_lt_one_of_one_lt h1_lt_t2
  obtain ⟨s, hs, _⟩ := adicCompletion_isSquare_of_sub_one_lt_one w h2 (1 - 4 / t ^ 2) hsub_lt
  have hsq : IsSquare (t ^ 2 - 4) := by
    refine ⟨t * s, ?_⟩
    have : t * s * (t * s) = t ^ 2 * s ^ 2 := by ring
    rw [this, hs]
    field_simp [ht0]
  rcases quatTraceSet_not_nonzero_square_of_anisotropic haniso ht with rfl | rfl | hns
  · exact lt_irrefl _ (hv2 ▸ hgt)
  · rw [Valuation.map_neg] at hgt; exact lt_irrefl _ (hv2 ▸ hgt)
  · exact hns hsq

/-- Global-to-local corollary of `quaternion_norm_local_integrality_of_anisotropic` for `t ∈ K`. -/
theorem quaternion_norm_local_integrality_K_of_anisotropic
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h2 : w.valuation K 2 = 1) {a b : K}
    (haniso : IsAnisotropicQuatNorm (algebraMap K (w.adicCompletion K) a)
      (algebraMap K (w.adicCompletion K) b))
    {t : K} (ht : t ∈ quatTraceSet a b) :
    w.valuation K t ≤ 1 := by
  obtain ⟨y₁, y₂, y₃, hy⟩ := ht
  have ht' : algebraMap K (w.adicCompletion K) t ∈
      quatTraceSet (algebraMap K (w.adicCompletion K) a) (algebraMap K (w.adicCompletion K) b) := by
    refine ⟨algebraMap K (w.adicCompletion K) y₁, algebraMap K (w.adicCompletion K) y₂,
      algebraMap K (w.adicCompletion K) y₃, ?_⟩
    have hmap := congrArg (algebraMap K (w.adicCompletion K)) hy
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hmap
  have hval := quaternion_norm_local_integrality_of_anisotropic w h2 haniso ht'
  rwa [valued_algebraMap_eq] at hval

/-- Standard explicit ramification parameters at an odd finite place `w`:
`w` is odd (`v_w(2) = 0`), `a` is an integer whose residue mod `w` is a non-square,
and `b` is a uniformizer (`v_w(b) = 1`, i.e. `w.valuation K b = WithZero.exp (-1)`). -/
def IsRamifiedQuatParamsAt
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (a b : K) : Prop :=
  w.valuation K 2 = 1 ∧
  (∃ a₀ : NumberField.RingOfIntegers K,
    algebraMap (NumberField.RingOfIntegers K) K a₀ = a ∧
    ¬ IsSquare (Ideal.Quotient.mk w.asIdeal a₀)) ∧
  w.valuation K b = WithZero.exp (-1)

/-- Helper: under `IsRamifiedQuatParamsAt`, `Valued.v (ι a) = 1` and its residue is a non-square. -/
lemma ramified_a_props {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) :
    Valued.v (algebraMap K (w.adicCompletion K) a) = 1 ∧
    ∀ ha_mem : algebraMap K (w.adicCompletion K) a ∈ w.adicCompletionIntegers K,
      ¬ IsSquare (IsLocalRing.residue (w.adicCompletionIntegers K)
        ⟨algebraMap K (w.adicCompletion K) a, ha_mem⟩) := by
  rcases hr.2.1 with ⟨a₀, rfl, ha_ns⟩
  have ha0_not : a₀ ∉ w.asIdeal := by
    intro hmem
    apply ha_ns
    have : Ideal.Quotient.mk w.asIdeal a₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [this]
    exact ⟨0, by simp⟩
  have hv_a : Valued.v (algebraMap K (w.adicCompletion K)
      (algebraMap (NumberField.RingOfIntegers K) K a₀)) = 1 := by
    rw [valued_algebraMap_eq, valuation_of_algebraMap]
    exact (w.intValuation_eq_one_iff).mpr ha0_not
  refine ⟨hv_a, fun ha_mem hsq => ?_⟩
  apply ha_ns
  have heq : (adicCompletion_residueEquiv w) (Ideal.Quotient.mk w.asIdeal a₀) =
      IsLocalRing.residue (w.adicCompletionIntegers K)
        ⟨algebraMap K (w.adicCompletion K)
          (algebraMap (NumberField.RingOfIntegers K) K a₀), ha_mem⟩ := by
    rw [adicCompletion_residueEquiv_apply]
    congr 1
  rw [← heq] at hsq
  rcases hsq with ⟨y, hy⟩
  refine ⟨(adicCompletion_residueEquiv w).symm y, ?_⟩
  apply (adicCompletion_residueEquiv w).injective
  rw [map_mul, RingEquiv.apply_symm_apply]
  exact hy

/-- Helper: if `v(a) = 1` and `a` is a non-square in the residue field of `O_{K_w}`,
then for all `u, v ∈ K_w`, `Valued.v (u² - a v²) = max (Valued.v u) (Valued.v v) ^ 2`
(in particular, it is nonzero when `(u, v) ≠ (0, 0)` and has EVEN additive valuation!). -/
lemma binary_norm_val_eq_max_sq
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) (u v : w.adicCompletion K) :
    Valued.v (u ^ 2 - algebraMap K (w.adicCompletion K) a * v ^ 2) =
      max (Valued.v u) (Valued.v v) ^ 2 := by
  have ⟨hv_a, ha_ns⟩ := ramified_a_props hr
  rcases lt_trichotomy (Valued.v u) (Valued.v v) with hlt | heq | hgt
  · have hlt2 : Valued.v (u ^ 2) <
        Valued.v (-(algebraMap K (w.adicCompletion K) a * v ^ 2)) := by
      rw [Valuation.map_neg, map_mul, hv_a, one_mul, map_pow, map_pow]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right _ hlt2,
      Valuation.map_neg, map_mul, hv_a, one_mul, map_pow, max_eq_right hlt.le]
  · by_cases hv0 : v = 0
    · have hu0 : u = 0 := by
        rw [hv0, map_zero] at heq
        exact (Valuation.zero_iff _).mp heq
      simp [hu0, hv0]
    · set q : w.adicCompletion K := u / v
      have hvq : Valued.v q = 1 := by
        rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).mpr hv0)]
      have hq_mem : q ∈ w.adicCompletionIntegers K := hvq.le
      have hfactor : u ^ 2 - algebraMap K (w.adicCompletion K) a * v ^ 2 =
          v ^ 2 * (q ^ 2 - algebraMap K (w.adicCompletion K) a) := by
        dsimp [q]; field_simp [hv0]
      have hqa_unit : Valued.v (q ^ 2 - algebraMap K (w.adicCompletion K) a) = 1 := by
        have hle : Valued.v (q ^ 2 - algebraMap K (w.adicCompletion K) a) ≤ 1 := by
          rw [sub_eq_add_neg]
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hvq, one_pow]
          · rw [Valuation.map_neg, hv_a]
        have hnotlt : ¬ Valued.v (q ^ 2 - algebraMap K (w.adicCompletion K) a) < 1 := by
          intro hlt
          apply ha_ns hv_a.le
          let qO : w.adicCompletionIntegers K := ⟨q, hq_mem⟩
          let aO : w.adicCompletionIntegers K := ⟨algebraMap K (w.adicCompletion K) a, hv_a.le⟩
          have hzero : IsLocalRing.residue (w.adicCompletionIntegers K) (qO ^ 2 - aO) = 0 := by
            rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
            exact hlt
          rw [map_sub, map_pow, sub_eq_zero] at hzero
          exact ⟨IsLocalRing.residue (w.adicCompletionIntegers K) qO, by rw [← sq, hzero]⟩
        exact le_antisymm hle (not_lt.mp hnotlt)
      rw [hfactor, map_mul, hqa_unit, mul_one, map_pow, heq, max_self]
  · have hlt2 : Valued.v (-(algebraMap K (w.adicCompletion K) a * v ^ 2)) <
        Valued.v (u ^ 2) := by
      rw [Valuation.map_neg, map_mul, hv_a, one_mul, map_pow, map_pow]
      exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hlt2,
      map_pow, max_eq_left hgt.le]

/-- Under `IsRamifiedQuatParamsAt`, the quaternion norm form `quatNorm a b` is anisotropic over `K_w`. -/
theorem isAnisotropicQuatNorm_of_ramified
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) :
    IsAnisotropicQuatNorm (algebraMap K (w.adicCompletion K) a)
      (algebraMap K (w.adicCompletion K) b) := by
  intro x₁ x₂ x₃ x₄ h0
  have heq : x₁ ^ 2 - algebraMap K (w.adicCompletion K) a * x₂ ^ 2 =
      algebraMap K (w.adicCompletion K) b *
        (x₃ ^ 2 - algebraMap K (w.adicCompletion K) a * x₄ ^ 2) := by
    unfold quatNorm at h0
    linear_combination h0
  have hv_eq := congrArg Valued.v heq
  rw [map_mul, binary_norm_val_eq_max_sq hr x₁ x₂, binary_norm_val_eq_max_sq hr x₃ x₄] at hv_eq
  have hvb : Valued.v (algebraMap K (w.adicCompletion K) b) = WithZero.exp (-1) := by
    rw [valued_algebraMap_eq]; exact hr.2.2
  rw [hvb] at hv_eq
  set M₁ : ℤᵐ⁰ := max (Valued.v x₁) (Valued.v x₂)
  set M₂ : ℤᵐ⁰ := max (Valued.v x₃) (Valued.v x₄)
  have hM₂ : M₂ = 0 := by
    by_contra hne
    have hM₁_ne : M₁ ≠ 0 := by
      intro h1
      rw [h1, zero_pow (by norm_num)] at hv_eq
      have hnz : WithZero.exp (-1 : ℤ) * M₂ ^ 2 ≠ 0 :=
        mul_ne_zero WithZero.exp_ne_zero (pow_ne_zero 2 hne)
      exact hnz hv_eq.symm
    obtain ⟨k₁, hk₁⟩ := WithZero.ne_zero_iff_exists.mp hM₁_ne
    obtain ⟨k₂, hk₂⟩ := WithZero.ne_zero_iff_exists.mp hne
    rw [← hk₁, ← hk₂] at hv_eq
    have heq' : ((k₁ ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) =
        ((Multiplicative.ofAdd (-1 : ℤ) * k₂ ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) := by
      simpa [WithZero.exp, WithZero.coe_mul, WithZero.coe_pow] using hv_eq
    have hadd := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp heq')
    simp only [toAdd_pow, toAdd_mul, toAdd_ofAdd, nsmul_eq_mul] at hadd
    omega
  have hM₁ : M₁ = 0 := by
    rw [hM₂, zero_pow (by norm_num), mul_zero] at hv_eq
    exact eq_zero_of_pow_eq_zero hv_eq
  have hx1 : Valued.v x₁ = 0 := le_antisymm (le_trans (le_max_left _ _) hM₁.le) zero_le
  have hx2 : Valued.v x₂ = 0 := le_antisymm (le_trans (le_max_right _ _) hM₁.le) zero_le
  have hx3 : Valued.v x₃ = 0 := le_antisymm (le_trans (le_max_left _ _) hM₂.le) zero_le
  have hx4 : Valued.v x₄ = 0 := le_antisymm (le_trans (le_max_right _ _) hM₂.le) zero_le
  exact ⟨(Valuation.zero_iff _).mp hx1, (Valuation.zero_iff _).mp hx2,
    (Valuation.zero_iff _).mp hx3, (Valuation.zero_iff _).mp hx4⟩

/-- Helper: every nonzero non-square `c ∈ K_w` is represented by `pureQuatForm a b` over `K_w`. -/
lemma pureQuatForm_represents_nonsquare
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) {c : w.adicCompletion K}
    (hc0 : c ≠ 0) (hc_ns : ¬ IsSquare c) :
    ∃ y₁ y₂ y₃ : w.adicCompletion K,
      pureQuatForm (algebraMap K (w.adicCompletion K) a)
        (algebraMap K (w.adicCompletion K) b) y₁ y₂ y₃ = c := by
  have h2 := hr.1
  obtain ⟨aK, haK_def⟩ : ∃ x : w.adicCompletion K, x = algebraMap K (w.adicCompletion K) a := ⟨_, rfl⟩
  obtain ⟨bK, hbK_def⟩ : ∃ x : w.adicCompletion K, x = algebraMap K (w.adicCompletion K) b := ⟨_, rfl⟩
  rw [← haK_def, ← hbK_def]
  have hvb : Valued.v bK = WithZero.exp (-1) := by
    rw [hbK_def, valued_algebraMap_eq]; exact hr.2.2
  have hb0 : bK ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvb; exact WithZero.exp_ne_zero hvb.symm
  have ⟨hv_a_raw, ha_ns_raw⟩ := ramified_a_props hr
  have hv_a : Valued.v aK = 1 := by rwa [← haK_def] at hv_a_raw
  have ha_ns : ∀ ha_mem : aK ∈ w.adicCompletionIntegers K,
      ¬ IsSquare (IsLocalRing.residue (w.adicCompletionIntegers K) ⟨aK, ha_mem⟩) := by
    subst haK_def; exact ha_ns_raw
  have ha0 : aK ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv_a; exact zero_ne_one hv_a
  have hvc_ne : Valued.v c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  obtain ⟨kc, hkc⟩ := WithZero.ne_zero_iff_exists.mp hvc_ne
  obtain ⟨n, hn_def⟩ : ∃ n : ℤ, n = -(Multiplicative.toAdd kc) := ⟨_, rfl⟩
  have hvc_exp : Valued.v c = WithZero.exp (-n) := by
    rw [← hkc, hn_def, WithZero.exp]
    simp
  obtain ⟨u, hu_def⟩ : ∃ u : w.adicCompletion K, u = c / bK ^ n := ⟨_, rfl⟩
  have hvu : Valued.v u = 1 := by
    rw [hu_def, map_div₀, map_zpow₀, hvc_exp, hvb, ← WithZero.exp_zsmul]
    simp
  let uO : w.adicCompletionIntegers K := ⟨u, hvu.le⟩
  let aO : w.adicCompletionIntegers K := ⟨aK, hv_a.le⟩
  let κ := IsLocalRing.ResidueField (w.adicCompletionIntegers K)
  let instFin : Fintype κ := Fintype.ofFinite κ
  let instDec : DecidableEq κ := Classical.decEq κ
  have h2κ : (2 : κ) ≠ 0 := residue_two_ne_zero_of_val_two_eq_one w h2
  have haκ0 : IsLocalRing.residue (w.adicCompletionIntegers K) aO ≠ 0 := by
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at h0
    exact lt_irrefl _ (hv_a ▸ h0)
  have huκ0 : IsLocalRing.residue (w.adicCompletionIntegers K) uO ≠ 0 := by
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at h0
    exact lt_irrefl _ (hvu ▸ h0)
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even valuation `n = 2 * k`: `u` is a non-square mod `w`, so `u / a` is a square!
    have hu_ns_κ : ¬ IsSquare (IsLocalRing.residue (w.adicCompletionIntegers K) uO) := by
      intro hsq_κ
      obtain ⟨s, hs⟩ := adicCompletion_isSquare_of_residue_isSquare w h2 (u := uO) hvu hsq_κ
      have hs' : u = s * s := hs
      apply hc_ns
      refine ⟨bK ^ k * s, ?_⟩
      have hbn : bK ^ n = (bK ^ k) ^ 2 := by
        rw [hk, zpow_add₀ hb0, sq]
      have hcu : c = bK ^ n * u := by
        rw [hu_def]; field_simp [zpow_ne_zero n hb0]
      rw [hcu, hbn, hs']
      ring
    have hdiv_sq_κ : IsSquare (IsLocalRing.residue (w.adicCompletionIntegers K) uO /
        IsLocalRing.residue (w.adicCompletionIntegers K) aO) :=
      @finite_field_nonsquare_div_nonsquare_isSquare κ _ instFin instDec h2κ _ _
        haκ0 huκ0 (ha_ns hv_a.le) hu_ns_κ
    have hva_inv : Valued.v (u / aK) = 1 := by
      rw [map_div₀, hvu, hv_a, div_one]
    let uaO : w.adicCompletionIntegers K := ⟨u / aK, hva_inv.le⟩
    have hua_res : IsLocalRing.residue (w.adicCompletionIntegers K) uaO =
        IsLocalRing.residue (w.adicCompletionIntegers K) uO /
          IsLocalRing.residue (w.adicCompletionIntegers K) aO := by
      have hmul : uaO * aO = uO := by
        apply Subtype.ext; change (u / aK) * aK = u
        exact div_mul_cancel₀ u ha0
      rw [eq_div_iff haκ0, ← map_mul, hmul]
    rw [← hua_res] at hdiv_sq_κ
    obtain ⟨s, hs⟩ := adicCompletion_isSquare_of_residue_isSquare w h2 (u := uaO) hva_inv hdiv_sq_κ
    refine ⟨bK ^ k * s, 0, 0, ?_⟩
    unfold pureQuatForm
    have hbn : bK ^ n = (bK ^ k) ^ 2 := by
      rw [hk, zpow_add₀ hb0, sq]
    have hcu : c = bK ^ n * u := by
      rw [hu_def]; field_simp [zpow_ne_zero n hb0]
    have hu_eq : u = aK * s ^ 2 := by
      have : u / aK = s * s := hs
      field_simp [ha0] at this
      exact this
    rw [hcu, hbn, hu_eq]
    ring
  · -- Odd valuation `n = 2 * k + 1`: solve `r₂² - a r₃² ≡ u (mod w)` by pigeonhole, then Hensel!
    obtain ⟨r₂κ, r₃κ, hrκ⟩ := @finite_field_binary_form_surjective κ _ instFin instDec h2κ _ haκ0
      (IsLocalRing.residue (w.adicCompletionIntegers K) uO)
    obtain ⟨r₂, rfl⟩ := IsLocalRing.residue_surjective r₂κ
    obtain ⟨r₃, rfl⟩ := IsLocalRing.residue_surjective r₃κ
    let dO : w.adicCompletionIntegers K := r₂ ^ 2 - aO * r₃ ^ 2
    have hd_res : IsLocalRing.residue (w.adicCompletionIntegers K) dO =
        IsLocalRing.residue (w.adicCompletionIntegers K) uO := by
      simpa [dO, map_sub, map_mul, map_pow] using hrκ
    have hd_unit : Valued.v (dO : w.adicCompletion K) = 1 := by
      have hle : Valued.v (dO : w.adicCompletion K) ≤ 1 := dO.2
      have hnotlt : ¬ Valued.v (dO : w.adicCompletion K) < 1 := by
        intro hlt
        have : IsLocalRing.residue (w.adicCompletionIntegers K) dO = 0 := by
          rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
          exact hlt
        exact huκ0 (hd_res ▸ this)
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hd0 : (dO : w.adicCompletion K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hd_unit; exact zero_ne_one hd_unit
    have hquot_lt : Valued.v (u / (dO : w.adicCompletion K) - 1) < 1 := by
      have hsub_res : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - dO) = 0 := by
        rw [map_sub, hd_res, sub_self]
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hsub_res
      have heq : u / (dO : w.adicCompletion K) - 1 = (u - (dO : w.adicCompletion K)) / dO := by
        field_simp [hd0]
      rw [heq, map_div₀, hd_unit, div_one]
      exact hsub_res
    obtain ⟨s, hs, _⟩ := adicCompletion_isSquare_of_sub_one_lt_one w h2 _ hquot_lt
    refine ⟨0, bK ^ k * (r₂ : w.adicCompletion K) * s,
      bK ^ k * (r₃ : w.adicCompletion K) * s, ?_⟩
    unfold pureQuatForm
    have hbn : bK ^ n = bK * (bK ^ k) ^ 2 := by
      rw [hk, zpow_add₀ hb0, zpow_one, two_mul, zpow_add₀ hb0, sq]; ring
    have hcu : c = bK ^ n * u := by
      rw [hu_def]; field_simp [zpow_ne_zero n hb0]
    have hu_eq : u = ((r₂ : w.adicCompletion K) ^ 2 - aK * (r₃ : w.adicCompletion K) ^ 2) * s ^ 2 := by
      rw [hs]
      change u = (dO : w.adicCompletion K) * (u / (dO : w.adicCompletion K))
      field_simp [hd0]
    rw [hcu, hbn, hu_eq]
    ring

/-- **Exact local characterization of `S_H(K_w)`** at any ramified odd finite place `w`. -/
theorem quaternion_norm_local_characterization
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) (t : w.adicCompletion K) :
    t ∈ quatTraceSet (algebraMap K (w.adicCompletion K) a)
      (algebraMap K (w.adicCompletion K) b) ↔
      t = 2 ∨ t = -2 ∨ ¬ IsSquare (t ^ 2 - 4) := by
  constructor
  · exact quatTraceSet_not_nonzero_square_of_anisotropic (isAnisotropicQuatNorm_of_ramified hr)
  · rintro (rfl | rfl | hns)
    · exact ⟨0, 0, 0, by norm_num⟩
    · exact ⟨0, 0, 0, by norm_num⟩
    · rw [mem_quatTraceSet_iff_pure]
      have hc0 : t ^ 2 - 4 ≠ 0 := by
        intro h0; exact hns ⟨0, by rw [h0, mul_zero]⟩
      exact pureQuatForm_represents_nonsquare hr hc0 hns

/-- **Self-Contained Local Integrality & Completeness via Quaternion Norm Forms
(`quaternion_norm_local_integrality`)**:
For any number field `K`, any odd finite place `w`, and ramified parameters `(a, b)`:
1. Every `t ∈ S_H(K_w)` lies in `O_{K_w}` (`Valued.v t ≤ 1`), and every `t ∈ S_H(K)` satisfies
   `w.valuation K t ≤ 1`.
2. Every `u ∈ O_{K_w}` (`Valued.v u ≤ 1`) is a sum of two elements `t₁, t₂ ∈ S_H(K_w)`,
   proved via our elementary finite-field pigeonhole lemma `pigeonhole_sumset_univ` on
   `B_q = A_q ∪ {2, -2}` in the residue field `κ(w)`. -/
theorem quaternion_norm_local_integrality
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) :
    (∀ t ∈ quatTraceSet (algebraMap K (w.adicCompletion K) a)
      (algebraMap K (w.adicCompletion K) b), Valued.v t ≤ 1) ∧
    (∀ t ∈ quatTraceSet a b, w.valuation K t ≤ 1) ∧
    (∀ u : w.adicCompletion K, Valued.v u ≤ 1 →
      ∃ t₁ ∈ quatTraceSet (algebraMap K (w.adicCompletion K) a)
        (algebraMap K (w.adicCompletion K) b),
      ∃ t₂ ∈ quatTraceSet (algebraMap K (w.adicCompletion K) a)
        (algebraMap K (w.adicCompletion K) b),
        t₁ + t₂ = u) := by
  have haniso := isAnisotropicQuatNorm_of_ramified hr
  refine ⟨fun t ht => quaternion_norm_local_integrality_of_anisotropic w hr.1 haniso ht,
    fun t ht => quaternion_norm_local_integrality_K_of_anisotropic w hr.1 haniso ht, ?_⟩
  intro u hu
  set aK : w.adicCompletion K := algebraMap K (w.adicCompletion K) a
  set bK : w.adicCompletion K := algebraMap K (w.adicCompletion K) b
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w hr.1
  have hvb : Valued.v bK = WithZero.exp (-1) := by
    dsimp [bK]; rw [valued_algebraMap_eq]; exact hr.2.2
  have hb0 : bK ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvb; exact WithZero.exp_ne_zero hvb.symm
  let κ := IsLocalRing.ResidueField (w.adicCompletionIntegers K)
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have h2κ : (2 : κ) ≠ 0 := residue_two_ne_zero_of_val_two_eq_one w hr.1
  let uO : w.adicCompletionIntegers K := ⟨u, hu⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ :=
    pigeonhole_sumset_univ κ h2κ (IsLocalRing.residue (w.adicCompletionIntegers K) uO)
  rw [mem_B_q] at hb₁ hb₂
  have mem_of_A_q : ∀ tO : w.adicCompletionIntegers K,
      ¬ IsSquare ((IsLocalRing.residue (w.adicCompletionIntegers K) tO) ^ 2 - 4) →
      (tO : w.adicCompletion K) ∈ quatTraceSet aK bK := by
    intro tO hns_κ
    rw [quaternion_norm_local_characterization hr]
    right; right
    rintro ⟨s, hs⟩
    have hsq_le : Valued.v (s ^ 2) ≤ 1 := by
      rw [sq, ← hs]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le (by rw [map_pow]; exact pow_le_one' tO.2 2)
          (by rw [show (4 : w.adicCompletion K) = 2 * 2 by norm_num, map_mul, hv2, mul_one]))
    have hs_le : Valued.v s ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have : (1 : ℤᵐ⁰) < Valued.v (s ^ 2) := by rw [map_pow]; exact withZero_one_lt_sq_of_one_lt hgt
      exact not_lt_of_ge hsq_le this
    let sO : w.adicCompletionIntegers K := ⟨s, hs_le⟩
    have hO : tO ^ 2 - 4 = sO * sO := by apply Subtype.ext; exact hs
    apply hns_κ
    refine ⟨IsLocalRing.residue (w.adicCompletionIntegers K) sO, ?_⟩
    have := congrArg (IsLocalRing.residue (w.adicCompletionIntegers K)) hO
    simpa [map_sub, map_pow, map_mul, map_ofNat] using this
  have mem_of_perturb : ∀ (eps : w.adicCompletion K) (_ : eps = 2 ∨ eps = -2)
      (cO : w.adicCompletionIntegers K) (_ : Valued.v (cO : w.adicCompletion K) = 1),
      eps + (cO : w.adicCompletion K) * bK ∈ quatTraceSet aK bK := by
    intro eps heps cO hc_unit
    rw [quaternion_norm_local_characterization hr]
    right; right
    have hfac : (eps + (cO : w.adicCompletion K) * bK) ^ 2 - 4 =
        (cO : w.adicCompletion K) * bK * (2 * eps + (cO : w.adicCompletion K) * bK) := by
      rcases heps with rfl | rfl <;> ring
    have hv2eps : Valued.v (2 * eps) = 1 := by
      rcases heps with rfl | rfl
      · rw [map_mul, hv2, mul_one]
      · rw [mul_neg, Valuation.map_neg, map_mul, hv2, mul_one]
    have hvcb : Valued.v ((cO : w.adicCompletion K) * bK) = WithZero.exp (-1) := by
      rw [map_mul, hc_unit, one_mul, hvb]
    have hvsum : Valued.v (2 * eps + (cO : w.adicCompletion K) * bK) = 1 := by
      have hlt : Valued.v ((cO : w.adicCompletion K) * bK) < Valued.v (2 * eps) := by
        rw [hvcb, hv2eps]
        exact WithZero.exp_lt_exp.mpr (by omega)
      rw [Valuation.map_add_eq_of_lt_left _ hlt, hv2eps]
    have hval_odd : Valued.v ((eps + (cO : w.adicCompletion K) * bK) ^ 2 - 4) =
        WithZero.exp (-1) := by
      rw [hfac, map_mul, hvcb, hvsum, mul_one]
    rintro ⟨s, hs⟩
    have hvsq : Valued.v s ^ 2 = WithZero.exp (-1) := by
      rw [← map_pow, sq, ← hs, hval_odd]
    have hs0 : Valued.v s ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hvsq; exact WithZero.exp_ne_zero hvsq.symm
    obtain ⟨ks, hks⟩ := WithZero.ne_zero_iff_exists.mp hs0
    rw [← hks] at hvsq
    have hsq' : ((ks ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) =
        ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) := by
      simpa [WithZero.exp, WithZero.coe_pow] using hvsq
    have hadd := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hsq')
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hadd
    omega
  have perturb_pair : ∀ (e₁ e₂ : w.adicCompletion K),
      (e₁ = 2 ∨ e₁ = -2) → (e₂ = 2 ∨ e₂ = -2) →
      Valued.v (u - (e₁ + e₂)) < 1 →
      ∃ t₁ ∈ quatTraceSet aK bK, ∃ t₂ ∈ quatTraceSet aK bK, t₁ + t₂ = u := by
    intro e₁ e₂ he₁ he₂ hdiff_lt
    have hd_le : Valued.v ((u - (e₁ + e₂)) / bK) ≤ 1 := by
      rw [map_div₀, hvb]
      by_cases h0 : Valued.v (u - (e₁ + e₂)) = 0
      · rw [h0, zero_div]; exact zero_le
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
        rw [← hk] at hdiff_lt ⊢
        have hk_neg : Multiplicative.toAdd k ≤ -1 := by
          have := withZero_toAdd_lt_zero_of_lt_one hdiff_lt
          omega
        change ((k : ℤᵐ⁰) / ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰)) ≤ (1 : ℤᵐ⁰)
        rw [← WithZero.coe_div, ← WithZero.coe_one, WithZero.coe_le_coe]
        change Multiplicative.toAdd (k / Multiplicative.ofAdd (-1 : ℤ)) ≤ 0
        rw [toAdd_div, toAdd_ofAdd]; omega
    let dO : w.adicCompletionIntegers K := ⟨(u - (e₁ + e₂)) / bK, hd_le⟩
    have hq3 : 3 ≤ Fintype.card κ := by
      have h1m1 : (1 : κ) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2κ
      have h01 : (0 : κ) ≠ 1 := zero_ne_one
      have h0m1 : (0 : κ) ≠ -1 := by intro h; exact zero_ne_one (neg_eq_zero.mp h.symm).symm
      have hcard3 : ({0, 1, -1} : Finset κ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h1m1]; simp [h01, h0m1]
      exact hcard3 ▸ Finset.card_le_univ _
    have hex_c : ∃ cκ : κ, cκ ≠ 0 ∧ cκ ≠ IsLocalRing.residue (w.adicCompletionIntegers K) dO := by
      let Sbad : Finset κ := {(0 : κ), IsLocalRing.residue (w.adicCompletionIntegers K) dO}
      have hcard2 : Sbad.card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ Sbad).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      obtain ⟨cκ, hcκ⟩ := hne
      simp only [Sbad, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hcκ
      exact ⟨cκ, hcκ.1, hcκ.2⟩
    obtain ⟨cκ, hcκ0, hcκd⟩ := hex_c
    obtain ⟨cO, hcO⟩ := IsLocalRing.residue_surjective cκ
    have hc_unit : Valued.v (cO : w.adicCompletion K) = 1 := by
      refine le_antisymm cO.2 (not_lt.mp fun hlt => hcκ0 ?_)
      rw [← hcO, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
      exact hlt
    have hdc_unit : Valued.v ((dO - cO : w.adicCompletionIntegers K) : w.adicCompletion K) = 1 := by
      refine le_antisymm (dO - cO).2 (not_lt.mp fun hlt => hcκd ?_)
      have hzero : IsLocalRing.residue (w.adicCompletionIntegers K) (dO - cO) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
        exact hlt
      rw [map_sub, hcO, sub_eq_zero] at hzero
      exact hzero.symm
    refine ⟨e₁ + (cO : w.adicCompletion K) * bK, mem_of_perturb e₁ he₁ cO hc_unit,
      e₂ + ((dO - cO : w.adicCompletionIntegers K) : w.adicCompletion K) * bK,
      mem_of_perturb e₂ he₂ (dO - cO) hdc_unit, ?_⟩
    change (e₁ + (cO : w.adicCompletion K) * bK) +
      (e₂ + ((u - (e₁ + e₂)) / bK - (cO : w.adicCompletion K)) * bK) = u
    field_simp [hb0]
    ring
  rcases hb₁ with rfl | rfl | hb₁_ns
  · rcases hb₂ with rfl | rfl | hb₂_ns
    · apply perturb_pair 2 2 (Or.inl rfl) (Or.inl rfl)
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - (2 + 2)) = 0 := by
        rw [map_sub, map_add, map_ofNat, ← hsum]; norm_num
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hres
    · apply perturb_pair 2 (-2) (Or.inl rfl) (Or.inr rfl)
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - (2 + -2)) = 0 := by
        rw [map_sub, map_add, map_neg, map_ofNat, ← hsum]; ring
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hres
    · refine ⟨2, ⟨0, 0, 0, by norm_num⟩, u - 2, mem_of_A_q (uO - 2) ?_, by ring⟩
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - 2) = b₂ := by
        rw [map_sub, map_ofNat, ← hsum]; ring
      rwa [hres]
  · rcases hb₂ with rfl | rfl | hb₂_ns
    · apply perturb_pair (-2) 2 (Or.inr rfl) (Or.inl rfl)
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - (-2 + 2)) = 0 := by
        rw [map_sub, map_add, map_neg, map_ofNat, ← hsum]; ring
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hres
    · apply perturb_pair (-2) (-2) (Or.inr rfl) (Or.inr rfl)
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - (-2 + -2)) = 0 := by
        rw [map_sub, map_add, map_neg, map_ofNat, ← hsum]; ring
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff] at hres
    · refine ⟨-2, ⟨0, 0, 0, by norm_num⟩, u + 2, mem_of_A_q (uO + 2) ?_, by ring⟩
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO + 2) = b₂ := by
        rw [map_add, map_ofNat, ← hsum]; ring
      rwa [hres]
  · rcases hb₂ with rfl | rfl | hb₂_ns
    · refine ⟨u - 2, mem_of_A_q (uO - 2) ?_, 2, ⟨0, 0, 0, by norm_num⟩, by ring⟩
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - 2) = b₁ := by
        rw [map_sub, map_ofNat, ← hsum]; ring
      rwa [hres]
    · refine ⟨u + 2, mem_of_A_q (uO + 2) ?_, -2, ⟨0, 0, 0, by norm_num⟩, by ring⟩
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO + 2) = b₁ := by
        rw [map_add, map_ofNat, ← hsum]; ring
      rwa [hres]
    · obtain ⟨t₁O, ht₁O⟩ := IsLocalRing.residue_surjective b₁
      refine ⟨(t₁O : w.adicCompletion K), mem_of_A_q t₁O (by rwa [ht₁O]),
        ((uO - t₁O : w.adicCompletionIntegers K) : w.adicCompletion K),
        mem_of_A_q (uO - t₁O) ?_, by change (t₁O : w.adicCompletion K) + (u - t₁O) = u; ring⟩
      have hres : IsLocalRing.residue (w.adicCompletionIntegers K) (uO - t₁O) = b₂ := by
        rw [map_sub, ht₁O, ← hsum]; ring
      rwa [hres]

/-- **Exact local equivalence for Lemma M2.5** at any ramified odd finite place `w`:
`a X₂² + b X₃² - a b X₄² = b z² (4 + b z²)` is solvable over `K_w` if and only if `z ∈ O_{K_w}`! -/
theorem lemma_M2_5_local_equivalence
    {w : HeightOneSpectrum (NumberField.RingOfIntegers K)} {a b : K}
    (hr : IsRamifiedQuatParamsAt w a b) (z : w.adicCompletion K) :
    (∃ X₂ X₃ X₄ : w.adicCompletion K,
      pureQuatForm (algebraMap K (w.adicCompletion K) a)
        (algebraMap K (w.adicCompletion K) b) X₂ X₃ X₄ =
        algebraMap K (w.adicCompletion K) b * z ^ 2 *
          (4 + algebraMap K (w.adicCompletion K) b * z ^ 2)) ↔
    Valued.v z ≤ 1 := by
  set aK : w.adicCompletion K := algebraMap K (w.adicCompletion K) a
  set bK : w.adicCompletion K := algebraMap K (w.adicCompletion K) b
  have hvb : Valued.v bK = WithZero.exp (-1) := by
    dsimp [bK]; rw [valued_algebraMap_eq]; exact hr.2.2
  have hv2 : Valued.v (2 : w.adicCompletion K) = 1 := valued_two_eq w hr.1
  have hv4 : Valued.v (4 : w.adicCompletion K) = 1 := by
    rw [show (4 : w.adicCompletion K) = 2 * 2 by norm_num, map_mul, hv2, mul_one]
  constructor
  · rintro ⟨X₂, X₃, X₄, hX⟩
    have ht_mem : (2 + bK * z ^ 2) ∈ quatTraceSet aK bK := by
      rw [mem_quatTraceSet_iff_pure]
      refine ⟨X₂, X₃, X₄, ?_⟩
      rw [hX]; ring
    have hval := (quaternion_norm_local_integrality hr).1 _ ht_mem
    by_contra hgt
    rw [not_le] at hgt
    have hz0 : Valued.v z ≠ 0 := by
      intro h0; rw [h0] at hgt; exact not_lt_of_ge zero_le hgt
    obtain ⟨kz, hkz⟩ := WithZero.ne_zero_iff_exists.mp hz0
    have hkz_pos : 1 ≤ Multiplicative.toAdd kz := by
      have := withZero_zero_lt_toAdd_of_one_lt (by rwa [hkz])
      omega
    have hbz_gt : (1 : ℤᵐ⁰) < Valued.v (bK * z ^ 2) := by
      rw [map_mul, map_pow, hvb, ← hkz]
      change (1 : ℤᵐ⁰) < ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) * (kz : ℤᵐ⁰) ^ 2
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_lt_coe]
      change 0 < Multiplicative.toAdd (Multiplicative.ofAdd (-1 : ℤ) * kz ^ 2)
      rw [toAdd_mul, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
      omega
    have hsum_gt : (1 : ℤᵐ⁰) < Valued.v (2 + bK * z ^ 2) := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rwa [hv2])]
      exact hbz_gt
    exact not_lt_of_ge hval hsum_gt
  · intro hz
    have h4ne : (4 : w.adicCompletion K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv4; exact zero_ne_one hv4
    have hlt : Valued.v ((1 + bK * z ^ 2 / 4) - 1) < 1 := by
      rw [add_sub_cancel_left, map_div₀, map_mul, map_pow, hvb, hv4, div_one]
      have hz2 : Valued.v z ^ 2 ≤ 1 := pow_le_one' hz 2
      calc WithZero.exp (-1 : ℤ) * Valued.v z ^ 2
          ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left hz2 zero_le
        _ = WithZero.exp (-1 : ℤ) := mul_one _
        _ < 1 := WithZero.exp_lt_exp.mpr (by omega)
    obtain ⟨s, hs, _⟩ := adicCompletion_isSquare_of_sub_one_lt_one w hr.1 _ hlt
    refine ⟨0, 2 * z * s, 0, ?_⟩
    unfold pureQuatForm
    have h4s : 4 + bK * z ^ 2 = (2 * s) ^ 2 := by
      calc 4 + bK * z ^ 2
          = 4 * (1 + bK * z ^ 2 / 4) := by field_simp [h4ne]
        _ = 4 * s ^ 2 := by rw [hs]
        _ = (2 * s) ^ 2 := by ring
    rw [h4s]
    ring

end QuaternionLocalIntegrality

/-! ## Section 4: Explicit 7-Variable Integer-Coefficient Semilocal Ring System (Lemma M2.5) -/

section SemilocalSevenVar

variable {K : Type*} [Field K] [NumberField K]

/-- The semilocal ring `O_{K, p₀} = ⋂_{w | p₀} O_{K, w}` of elements integral at all primes
above `p₀`. -/
def SemilocalRing (K : Type*) [Field K] [NumberField K] (p₀ : ℕ) : Set K :=
  {z : K | ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
    (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal → w.valuation K z ≤ 1}

/-- The explicit 7-variable integer-coefficient Diophantine predicate of Lemma M2.5:
`∃ z₁ X₂ X₃ X₄ Y₂ Y₃ Y₄ ∈ K`,
`ℓ X₂² + b X₃² - ℓ b X₄² = b z₁² (4 + b z₁²)` and
`ℓ Y₂² + b' Y₃² - ℓ b' Y₄² = b' (z - z₁)² (4 + b' (z - z₁)²)`,
where `b = p₀ q` and `b' = p₀ q'`. -/
def SemilocalSevenVarPred (K : Type*) [CommRing K] (p₀ q q' ℓ : ℕ) (z : K) : Prop :=
  let b : K := ((p₀ * q : ℕ) : K)
  let b' : K := ((p₀ * q' : ℕ) : K)
  ∃ z₁ X₂ X₃ X₄ Y₂ Y₃ Y₄ : K,
    pureQuatForm (ℓ : K) b X₂ X₃ X₄ = b * z₁ ^ 2 * (4 + b * z₁ ^ 2) ∧
    pureQuatForm (ℓ : K) b' Y₂ Y₃ Y₄ = b' * (z - z₁) ^ 2 * (4 + b' * (z - z₁) ^ 2)

/-- First explicit integer-coefficient polynomial in `ℤ[z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]`
for Lemma M2.5. -/
noncomputable def semilocalPoly₁ (p₀ q ℓ : ℕ) : MvPolynomial (Fin 8) ℤ :=
  let b : MvPolynomial (Fin 8) ℤ := MvPolynomial.C (p₀ * q : ℤ)
  let l : MvPolynomial (Fin 8) ℤ := MvPolynomial.C (ℓ : ℤ)
  let z₁ := MvPolynomial.X (1 : Fin 8)
  let X₂ := MvPolynomial.X (2 : Fin 8)
  let X₃ := MvPolynomial.X (3 : Fin 8)
  let X₄ := MvPolynomial.X (4 : Fin 8)
  l * X₂ ^ 2 + b * X₃ ^ 2 - l * b * X₄ ^ 2 - b * z₁ ^ 2 * (4 + b * z₁ ^ 2)

/-- Second explicit integer-coefficient polynomial in `ℤ[z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]`
for Lemma M2.5. -/
noncomputable def semilocalPoly₂ (p₀ q' ℓ : ℕ) : MvPolynomial (Fin 8) ℤ :=
  let b' : MvPolynomial (Fin 8) ℤ := MvPolynomial.C (p₀ * q' : ℤ)
  let l : MvPolynomial (Fin 8) ℤ := MvPolynomial.C (ℓ : ℤ)
  let z := MvPolynomial.X (0 : Fin 8)
  let z₁ := MvPolynomial.X (1 : Fin 8)
  let Y₂ := MvPolynomial.X (5 : Fin 8)
  let Y₃ := MvPolynomial.X (6 : Fin 8)
  let Y₄ := MvPolynomial.X (7 : Fin 8)
  l * Y₂ ^ 2 + b' * Y₃ ^ 2 - l * b' * Y₄ ^ 2 - b' * (z - z₁) ^ 2 * (4 + b' * (z - z₁) ^ 2)

/-- Equivalence between `SemilocalSevenVarPred` and simultaneous vanishing of the two explicit
integer-coefficient polynomials `semilocalPoly₁`, `semilocalPoly₂ ∈ ℤ[X₀, ..., X₇]`. -/
theorem semilocalSevenVarPred_iff_mvPoly (K : Type*) [CommRing K] (p₀ q q' ℓ : ℕ) (z : K) :
    SemilocalSevenVarPred K p₀ q q' ℓ z ↔
      ∃ z₁ X₂ X₃ X₄ Y₂ Y₃ Y₄ : K,
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₁ p₀ q ℓ) = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₂ p₀ q' ℓ) = 0 := by
  simp only [SemilocalSevenVarPred, semilocalPoly₁, semilocalPoly₂, pureQuatForm]
  constructor <;> rintro ⟨z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄, h₁, h₂⟩ <;>
    refine ⟨z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄, ?_, ?_⟩
  · simpa [sub_eq_zero, Nat.cast_mul] using h₁
  · simpa [sub_eq_zero, Nat.cast_mul] using h₂
  · simpa [sub_eq_zero, Nat.cast_mul] using h₁
  · simpa [sub_eq_zero, Nat.cast_mul] using h₂

/-- Helper: if `p` and `r` are coprime natural numbers and `(p : 𝓞 K) ∈ w.asIdeal`,
then `(r : 𝓞 K) ∉ w.asIdeal` and `w.valuation K (r : K) = 1`. -/
lemma valuation_natCast_eq_one_of_coprime
    (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) {p r : ℕ}
    (hp : (p : NumberField.RingOfIntegers K) ∈ w.asIdeal) (hcop : Nat.Coprime p r) :
    w.valuation K (r : K) = 1 := by
  have hr_not : (r : NumberField.RingOfIntegers K) ∉ w.asIdeal := by
    intro hr
    have hbez := Nat.gcd_eq_gcd_ab p r
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : NumberField.RingOfIntegers K) =
        (p : NumberField.RingOfIntegers K) * (Nat.gcdA p r : NumberField.RingOfIntegers K) +
        (r : NumberField.RingOfIntegers K) * (Nat.gcdB p r : NumberField.RingOfIntegers K) := by
      have := congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K) hbez
      simpa using this
    have h1mem : (1 : NumberField.RingOfIntegers K) ∈ w.asIdeal := by
      rw [h1]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hp) (w.asIdeal.mul_mem_right _ hr)
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  have hcast : (r : K) = algebraMap (NumberField.RingOfIntegers K) K (r : NumberField.RingOfIntegers K) := by
    simp
  rw [hcast, valuation_of_algebraMap]
  exact (w.intValuation_eq_one_iff).mpr hr_not

/-- **Unconditional Soundness of the 7-variable semilocal system (Lemma M2.5)**:
Over ANY number field `K`, for any odd prime `p₀`, distinct primes `q, q' ≠ p₀`, and `ℓ : ℕ`,
if `p₀` is unramified at every `w | p₀` and `ℓ` is a non-square mod `w` at every `w | p₀`,
then EVERY `z ∈ K` satisfying `SemilocalSevenVarPred K p₀ q q' ℓ z` lies in
`SemilocalRing K p₀ = ⋂_{w | p₀} O_{K, w}`. Zero Hasse–Minkowski needed for soundness! -/
theorem semilocal_seven_var_soundness
    {p₀ q q' ℓ : ℕ} (hp₀ : Nat.Prime p₀) (hp₀_odd : p₀ ≠ 2)
    (hq : Nat.Prime q) (hq' : Nat.Prime q') (hpq : p₀ ≠ q) (hpq' : p₀ ≠ q')
    (hunram : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        w.valuation K (p₀ : K) = WithZero.exp (-1))
    (hns : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)))
    {z : K} (hz : SemilocalSevenVarPred K p₀ q q' ℓ z) :
    z ∈ SemilocalRing K p₀ := by
  intro w hw
  rcases hz with ⟨z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄, hX, hY⟩
  have hv2 : w.valuation K 2 = 1 :=
    valuation_natCast_eq_one_of_coprime w hw
      ((Nat.coprime_primes hp₀ Nat.prime_two).mpr hp₀_odd)
  have hvq : w.valuation K (q : K) = 1 :=
    valuation_natCast_eq_one_of_coprime w hw
      ((Nat.coprime_primes hp₀ hq).mpr hpq)
  have hvq' : w.valuation K (q' : K) = 1 :=
    valuation_natCast_eq_one_of_coprime w hw
      ((Nat.coprime_primes hp₀ hq').mpr hpq')
  have hvb : w.valuation K ((p₀ * q : ℕ) : K) = WithZero.exp (-1) := by
    rw [Nat.cast_mul, map_mul, hunram w hw, hvq, mul_one]
  have hvb' : w.valuation K ((p₀ * q' : ℕ) : K) = WithZero.exp (-1) := by
    rw [Nat.cast_mul, map_mul, hunram w hw, hvq', mul_one]
  have hr₁ : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q : ℕ) : K) :=
    ⟨hv2, ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns w hw⟩, hvb⟩
  have hr₂ : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q' : ℕ) : K) :=
    ⟨hv2, ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns w hw⟩, hvb'⟩
  have hz₁ : w.valuation K z₁ ≤ 1 := by
    have hX' : pureQuatForm (algebraMap K (w.adicCompletion K) (ℓ : K))
        (algebraMap K (w.adicCompletion K) ((p₀ * q : ℕ) : K))
        (algebraMap K (w.adicCompletion K) X₂)
        (algebraMap K (w.adicCompletion K) X₃)
        (algebraMap K (w.adicCompletion K) X₄) =
        algebraMap K (w.adicCompletion K) ((p₀ * q : ℕ) : K) *
          (algebraMap K (w.adicCompletion K) z₁) ^ 2 *
          (4 + algebraMap K (w.adicCompletion K) ((p₀ * q : ℕ) : K) *
            (algebraMap K (w.adicCompletion K) z₁) ^ 2) := by
      have hmap := congrArg (algebraMap K (w.adicCompletion K)) hX
      simpa [pureQuatForm, map_sub, map_add, map_mul, map_pow, map_ofNat] using hmap
    have hv := (lemma_M2_5_local_equivalence hr₁ (algebraMap K (w.adicCompletion K) z₁)).mp
      ⟨_, _, _, hX'⟩
    rwa [valued_algebraMap_eq] at hv
  have hz₂ : w.valuation K (z - z₁) ≤ 1 := by
    have hY' : pureQuatForm (algebraMap K (w.adicCompletion K) (ℓ : K))
        (algebraMap K (w.adicCompletion K) ((p₀ * q' : ℕ) : K))
        (algebraMap K (w.adicCompletion K) Y₂)
        (algebraMap K (w.adicCompletion K) Y₃)
        (algebraMap K (w.adicCompletion K) Y₄) =
        algebraMap K (w.adicCompletion K) ((p₀ * q' : ℕ) : K) *
          (algebraMap K (w.adicCompletion K) (z - z₁)) ^ 2 *
          (4 + algebraMap K (w.adicCompletion K) ((p₀ * q' : ℕ) : K) *
            (algebraMap K (w.adicCompletion K) (z - z₁)) ^ 2) := by
      have hmap := congrArg (algebraMap K (w.adicCompletion K)) hY
      simpa [pureQuatForm, map_sub, map_add, map_mul, map_pow, map_ofNat] using hmap
    have hv := (lemma_M2_5_local_equivalence hr₂ (algebraMap K (w.adicCompletion K) (z - z₁))).mp
      ⟨_, _, _, hY'⟩
    rwa [valued_algebraMap_eq] at hv
  rw [show z = z₁ + (z - z₁) by ring]
  exact le_trans (Valuation.map_add _ _ _) (max_le hz₁ hz₂)

/-- Helper: every element `z` of a number field `K` can be written as `α / d` with `α ∈ 𝓞 K`
and `d : ℕ`, `d > 0`. -/
lemma exists_ringOfIntegers_div_nat (z : K) :
    ∃ (α : NumberField.RingOfIntegers K) (d : ℕ), 0 < d ∧
      z = algebraMap (NumberField.RingOfIntegers K) K α / (d : K) := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hb_int : IsIntegral ℤ b := IsIntegral.of_finite ℤ b
  let P : Polynomial ℤ := minpoly ℤ b
  have hP0 : P.coeff 0 ≠ 0 := by
    have hirr : Irreducible P := minpoly.irreducible hb_int
    intro hc0
    have hX : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
    rcases hX with ⟨Q, hQ⟩
    have hdegX : (Polynomial.X : Polynomial ℤ).natDegree = 1 := Polynomial.natDegree_X
    rcases hirr.isUnit_or_isUnit hQ with hXu | hQu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hXu; omega
    · have haev : Polynomial.aeval b P = 0 := minpoly.aeval ℤ _
      rw [hQ, map_mul, Polynomial.aeval_X] at haev
      rcases mul_eq_zero.mp haev with hb' | hQ0
      · exact hb0 hb'
      · have hQdeg := Polynomial.natDegree_eq_zero_of_isUnit hQu
        have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
        rw [hQeq, Polynomial.aeval_C] at hQ0
        have hQc0 : Q.coeff 0 = 0 := by
          have h0 : (Q.coeff 0 : NumberField.RingOfIntegers K) = 0 := by simpa using hQ0
          exact (Int.cast_eq_zero (α := NumberField.RingOfIntegers K)).mp h0
        rw [hQc0, map_zero] at hQeq
        rw [hQeq, mul_zero] at hQ
        exact hirr.ne_zero hQ
  have hbdvd : b ∣ (P.coeff 0 : NumberField.RingOfIntegers K) := by
    have haev : Polynomial.aeval b P = 0 := minpoly.aeval ℤ _
    have hPsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX :=
      (Polynomial.X_mul_divX_add P).symm.trans (add_comm _ _)
    rw [hPsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast] at haev
    refine ⟨-(Polynomial.aeval b P.divX), ?_⟩
    linear_combination haev
  obtain ⟨c, hc⟩ := hbdvd
  have hbc : algebraMap (NumberField.RingOfIntegers K) K b *
      algebraMap (NumberField.RingOfIntegers K) K c = (P.coeff 0 : K) := by
    have := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hc
    simpa [map_mul] using this.symm
  have hbK0 : algebraMap (NumberField.RingOfIntegers K) K b ≠ 0 := by
    intro h0; exact hb0 (IsFractionRing.injective _ K (by simpa using h0))
  have hPc0K : (P.coeff 0 : K) ≠ 0 := Int.cast_ne_zero.mpr hP0
  have hcK0 : algebraMap (NumberField.RingOfIntegers K) K c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hbc; exact hPc0K hbc.symm
  set d : ℕ := (P.coeff 0).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hP0
  rcases Int.natAbs_eq (P.coeff 0) with hpos | hneg
  · refine ⟨a * c, d, hd_pos, ?_⟩
    rw [← hab, map_mul]
    have hcast : (d : K) = (P.coeff 0 : K) := by
      have := congrArg (Int.cast : ℤ → K) hpos.symm
      simpa [d] using this
    rw [hcast, ← hbc]
    field_simp [hbK0, hcK0]
  · refine ⟨-(a * c), d, hd_pos, ?_⟩
    rw [← hab, map_neg, map_mul]
    have hcast : (d : K) = -(P.coeff 0 : K) := by
      have := congrArg (Int.cast : ℤ → K) hneg
      simp only [Int.cast_neg, Int.cast_natCast] at this
      dsimp [d]; linear_combination this
    rw [hcast, ← hbc]
    field_simp [hbK0, hcK0]

/-- **Unconditional Bézout Weak-Approximation Splitting (`semilocal_weak_approx_split`)**:
For any number field `K`, any `p₀ : ℕ`, and any two distinct primes `q ≠ q'`, every
`z ∈ SemilocalRing K p₀` splits as `z = z₁ + (z - z₁)` with
`z₁ ∈ SemilocalRing K p₀ ∩ SemilocalRing K q` and
`z - z₁ ∈ SemilocalRing K p₀ ∩ SemilocalRing K q'`. -/
theorem semilocal_weak_approx_split
    {p₀ q q' : ℕ} (hq : Nat.Prime q) (hq' : Nat.Prime q') (hqq' : q ≠ q')
    {z : K} (hz : z ∈ SemilocalRing K p₀) :
    ∃ z₁ : K,
      z₁ ∈ SemilocalRing K p₀ ∧
      z₁ ∈ SemilocalRing K q ∧
      (z - z₁) ∈ SemilocalRing K p₀ ∧
      (z - z₁) ∈ SemilocalRing K q' := by
  obtain ⟨α, d, hd_pos, hzd⟩ := exists_ringOfIntegers_div_nat z
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set B : ℕ := q ^ (d.factorization q) with hB_def
  set C : ℕ := q' ^ (d.factorization q') with hC_def
  have hB_dvd : B ∣ d := Nat.ordProj_dvd d q
  have hC_dvd : C ∣ d := Nat.ordProj_dvd d q'
  obtain ⟨d₁, hd₁⟩ := hB_dvd
  obtain ⟨d₂, hd₂⟩ := hC_dvd
  have hq_ndvd_d₁ : ¬ q ∣ d₁ := by
    intro hdiv
    have hpow : q ^ (d.factorization q + 1) ∣ d := by
      rcases hdiv with ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      calc d = B * (q * m) := hd₁
        _ = q ^ (d.factorization q + 1) * m := by rw [hB_def, pow_succ]; ring
    have hle := (hq.pow_dvd_iff_le_factorization hd_ne).mp hpow
    omega
  have hq'_ndvd_d₂ : ¬ q' ∣ d₂ := by
    intro hdiv
    have hpow : q' ^ (d.factorization q' + 1) ∣ d := by
      rcases hdiv with ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      calc d = C * (q' * m) := hd₂
        _ = q' ^ (d.factorization q' + 1) * m := by rw [hC_def, pow_succ]; ring
    have hle := (hq'.pow_dvd_iff_le_factorization hd_ne).mp hpow
    omega
  have hcop : Nat.Coprime B C :=
    ((Nat.coprime_primes hq hq').mpr hqq').pow _ _
  have hbez := Nat.gcd_eq_gcd_ab B C
  rw [hcop.gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA B C
  set v : ℤ := Nat.gcdB B C
  have huv : (u : K) * (B : K) + (v : K) * (C : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hbez.symm
    push_cast at this
    linear_combination this
  let z₁ : K := (u : K) * (B : K) * z
  have hz_sub : z - z₁ = (v : K) * (C : K) * z := by
    dsimp [z₁]
    linear_combination -z * huv
  have hv_int_le : ∀ (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (m : ℤ),
      w.valuation K (m : K) ≤ 1 := by
    intro w m
    have hcast : (m : K) = algebraMap (NumberField.RingOfIntegers K) K (m : NumberField.RingOfIntegers K) := by
      simp
    rw [hcast, valuation_of_algebraMap]
    exact w.intValuation_le_one _
  have hv_nat_le : ∀ (w : HeightOneSpectrum (NumberField.RingOfIntegers K)) (m : ℕ),
      w.valuation K (m : K) ≤ 1 := by
    intro w m
    simpa using hv_int_le w (m : ℤ)
  have hB0 : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
  have hC0 : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq'.ne_zero)
  refine ⟨z₁, ?_, ?_, ?_, ?_⟩
  · intro w hw
    dsimp [z₁]
    rw [map_mul, map_mul]
    calc w.valuation K (u : K) * w.valuation K (B : K) * w.valuation K z
        ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' (hv_int_le w u) (hv_nat_le w B)) (hz w hw)
      _ = 1 := by simp
  · intro w hw
    have hz₁_eq : z₁ = ((u : K) * algebraMap (NumberField.RingOfIntegers K) K α) / (d₁ : K) := by
      dsimp [z₁]
      rw [hzd, hd₁, Nat.cast_mul]
      field_simp [hB0]
    have hcop_q : Nat.Coprime q d₁ := hq.coprime_iff_not_dvd.mpr hq_ndvd_d₁
    have hvd₁ : w.valuation K (d₁ : K) = 1 :=
      valuation_natCast_eq_one_of_coprime w hw hcop_q
    rw [hz₁_eq, map_div₀, map_mul, valuation_of_algebraMap, hvd₁, div_one]
    calc w.valuation K (u : K) * w.intValuation α
        ≤ 1 * 1 := mul_le_mul' (hv_int_le w u) (w.intValuation_le_one α)
      _ = 1 := by simp
  · intro w hw
    rw [hz_sub, map_mul, map_mul]
    calc w.valuation K (v : K) * w.valuation K (C : K) * w.valuation K z
        ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' (hv_int_le w v) (hv_nat_le w C)) (hz w hw)
      _ = 1 := by simp
  · intro w hw
    have hz₂_eq : z - z₁ = ((v : K) * algebraMap (NumberField.RingOfIntegers K) K α) / (d₂ : K) := by
      rw [hz_sub, hzd, hd₂, Nat.cast_mul]
      field_simp [hC0]
    have hcop_q' : Nat.Coprime q' d₂ := hq'.coprime_iff_not_dvd.mpr hq'_ndvd_d₂
    have hvd₂ : w.valuation K (d₂ : K) = 1 :=
      valuation_natCast_eq_one_of_coprime w hw hcop_q'
    rw [hz₂_eq, map_div₀, map_mul, valuation_of_algebraMap, hvd₂, div_one]
    calc w.valuation K (v : K) * w.intValuation α
        ≤ 1 * 1 := mul_le_mul' (hv_int_le w v) (w.intValuation_le_one α)
      _ = 1 := by simp

/-- Hasse–Minkowski local-to-global representability hypothesis for the pure ternary quaternion
form `pureQuatForm a b` with ramification set `S`: if `c ∈ K` is locally represented at every
place `w ∈ S` (all places outside `S` being split where the form is isotropic/universal), then
`c` is represented over `K`. Passed as an explicit `Prop` hypothesis (zero custom axioms). -/
def HasseMinkowskiTernary (K : Type*) [Field K] [NumberField K] (a b : K)
    (S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K))) : Prop :=
  ∀ c : K,
    (∀ w ∈ S, ∃ X₂ X₃ X₄ : w.adicCompletion K,
      pureQuatForm (algebraMap K (w.adicCompletion K) a)
        (algebraMap K (w.adicCompletion K) b) X₂ X₃ X₄ =
        algebraMap K (w.adicCompletion K) c) →
    ∃ X₂ X₃ X₄ : K, pureQuatForm a b X₂ X₃ X₄ = c

/-- **Explicit 7-variable integer-coefficient definition of `⋂_{w | p₀} O_{K, w}` (Lemma M2.5,
discharging Daans Prop 5.3 for split odd primes `p₀`)**:
Over ANY number field `K`, for odd primes `p₀, q, q'` (pairwise distinct) unramified in `K`
and `ℓ : ℕ` non-square mod `w` at every `w | p₀ q q'`, under Hasse–Minkowski for the two
quaternion algebras `(ℓ, p₀ q)_K` and `(ℓ, p₀ q')_K`, the explicit 7-variable integer-coefficient
polynomial system `SemilocalSevenVarPred K p₀ q q' ℓ` defines `SemilocalRing K p₀` exactly. -/
theorem semilocal_ring_explicit_seven_var
    {p₀ q q' ℓ : ℕ}
    (hp₀ : Nat.Prime p₀) (hp₀_odd : p₀ ≠ 2)
    (hq : Nat.Prime q) (hq_odd : q ≠ 2)
    (hq' : Nat.Prime q') (hq'_odd : q' ≠ 2)
    (hpq : p₀ ≠ q) (hpq' : p₀ ≠ q') (hqq' : q ≠ q')
    (hunram_p₀ : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        w.valuation K (p₀ : K) = WithZero.exp (-1))
    (hunram_q : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (q : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        w.valuation K (q : K) = WithZero.exp (-1))
    (hunram_q' : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (q' : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        w.valuation K (q' : K) = WithZero.exp (-1))
    (hns_p₀ : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)))
    (hns_q : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (q : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)))
    (hns_q' : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (q' : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)))
    (hHM₁ : HasseMinkowskiTernary K (ℓ : K) ((p₀ * q : ℕ) : K)
      {w | (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal ∨
           (q : NumberField.RingOfIntegers K) ∈ w.asIdeal})
    (hHM₂ : HasseMinkowskiTernary K (ℓ : K) ((p₀ * q' : ℕ) : K)
      {w | (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal ∨
           (q' : NumberField.RingOfIntegers K) ∈ w.asIdeal})
    (z : K) :
    SemilocalSevenVarPred K p₀ q q' ℓ z ↔ z ∈ SemilocalRing K p₀ := by
  constructor
  · exact semilocal_seven_var_soundness hp₀ hp₀_odd hq hq' hpq hpq' hunram_p₀ hns_p₀
  · intro hz
    obtain ⟨z₁, hz₁_p₀, hz₁_q, hz₂_p₀, hz₂_q'⟩ := semilocal_weak_approx_split hq hq' hqq' hz
    have hX : ∃ X₂ X₃ X₄ : K,
        pureQuatForm (ℓ : K) ((p₀ * q : ℕ) : K) X₂ X₃ X₄ =
          ((p₀ * q : ℕ) : K) * z₁ ^ 2 * (4 + ((p₀ * q : ℕ) : K) * z₁ ^ 2) := by
      apply hHM₁
      intro w hw
      have hcast :
          algebraMap K (w.adicCompletion K)
            (((p₀ * q : ℕ) : K) * z₁ ^ 2 * (4 + ((p₀ * q : ℕ) : K) * z₁ ^ 2)) =
          algebraMap K (w.adicCompletion K) ((p₀ * q : ℕ) : K) *
            (algebraMap K (w.adicCompletion K) z₁) ^ 2 *
            (4 + algebraMap K (w.adicCompletion K) ((p₀ * q : ℕ) : K) *
              (algebraMap K (w.adicCompletion K) z₁) ^ 2) := by
        simp [map_mul, map_add, map_pow, map_ofNat]
      rw [hcast]
      rcases hw with hwp | hwq
      · have hr : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q : ℕ) : K) := by
          refine ⟨valuation_natCast_eq_one_of_coprime w hwp
              ((Nat.coprime_primes hp₀ Nat.prime_two).mpr hp₀_odd),
            ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns_p₀ w hwp⟩, ?_⟩
          rw [Nat.cast_mul, map_mul, hunram_p₀ w hwp,
            valuation_natCast_eq_one_of_coprime w hwp ((Nat.coprime_primes hp₀ hq).mpr hpq),
            mul_one]
        exact (lemma_M2_5_local_equivalence hr (algebraMap K (w.adicCompletion K) z₁)).mpr
          (by rw [valued_algebraMap_eq]; exact hz₁_p₀ w hwp)
      · have hr : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q : ℕ) : K) := by
          refine ⟨valuation_natCast_eq_one_of_coprime w hwq
              ((Nat.coprime_primes hq Nat.prime_two).mpr hq_odd),
            ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns_q w hwq⟩, ?_⟩
          rw [Nat.cast_mul, map_mul,
            valuation_natCast_eq_one_of_coprime w hwq ((Nat.coprime_primes hq hp₀).mpr hpq.symm),
            hunram_q w hwq, one_mul]
        exact (lemma_M2_5_local_equivalence hr (algebraMap K (w.adicCompletion K) z₁)).mpr
          (by rw [valued_algebraMap_eq]; exact hz₁_q w hwq)
    have hY : ∃ Y₂ Y₃ Y₄ : K,
        pureQuatForm (ℓ : K) ((p₀ * q' : ℕ) : K) Y₂ Y₃ Y₄ =
          ((p₀ * q' : ℕ) : K) * (z - z₁) ^ 2 * (4 + ((p₀ * q' : ℕ) : K) * (z - z₁) ^ 2) := by
      apply hHM₂
      intro w hw
      have hcast :
          algebraMap K (w.adicCompletion K)
            (((p₀ * q' : ℕ) : K) * (z - z₁) ^ 2 * (4 + ((p₀ * q' : ℕ) : K) * (z - z₁) ^ 2)) =
          algebraMap K (w.adicCompletion K) ((p₀ * q' : ℕ) : K) *
            (algebraMap K (w.adicCompletion K) (z - z₁)) ^ 2 *
            (4 + algebraMap K (w.adicCompletion K) ((p₀ * q' : ℕ) : K) *
              (algebraMap K (w.adicCompletion K) (z - z₁)) ^ 2) := by
        simp [map_mul, map_add, map_pow, map_ofNat]
      rw [hcast]
      rcases hw with hwp | hwq'
      · have hr : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q' : ℕ) : K) := by
          refine ⟨valuation_natCast_eq_one_of_coprime w hwp
              ((Nat.coprime_primes hp₀ Nat.prime_two).mpr hp₀_odd),
            ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns_p₀ w hwp⟩, ?_⟩
          rw [Nat.cast_mul, map_mul, hunram_p₀ w hwp,
            valuation_natCast_eq_one_of_coprime w hwp ((Nat.coprime_primes hp₀ hq').mpr hpq'),
            mul_one]
        exact (lemma_M2_5_local_equivalence hr (algebraMap K (w.adicCompletion K) (z - z₁))).mpr
          (by rw [valued_algebraMap_eq]; exact hz₂_p₀ w hwp)
      · have hr : IsRamifiedQuatParamsAt w (ℓ : K) ((p₀ * q' : ℕ) : K) := by
          refine ⟨valuation_natCast_eq_one_of_coprime w hwq'
              ((Nat.coprime_primes hq' Nat.prime_two).mpr hq'_odd),
            ⟨(ℓ : NumberField.RingOfIntegers K), by simp, hns_q' w hwq'⟩, ?_⟩
          rw [Nat.cast_mul, map_mul,
            valuation_natCast_eq_one_of_coprime w hwq' ((Nat.coprime_primes hq' hp₀).mpr hpq'.symm),
            hunram_q' w hwq', one_mul]
        exact (lemma_M2_5_local_equivalence hr (algebraMap K (w.adicCompletion K) (z - z₁))).mpr
          (by rw [valued_algebraMap_eq]; exact hz₂_q' w hwq')
    obtain ⟨X₂, X₃, X₄, hX⟩ := hX
    obtain ⟨Y₂, Y₃, Y₄, hY⟩ := hY
    exact ⟨z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄, hX, hY⟩

/-- **Split-prime Legendre bridge**: if `w | p` has degree-1 residue field (`Ideal.absNorm w.asIdeal = p`,
as holds whenever `p` splits completely in `K`) and `legendreSym p (ℓ : ℤ) = -1`, then
`(ℓ : 𝓞 K)` is a non-square modulo `w.asIdeal`. -/
theorem not_isSquare_mod_split_prime
    {p ℓ : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hwp : (p : NumberField.RingOfIntegers K) ∈ w.asIdeal)
    (hnorm : Ideal.absNorm w.asIdeal = p)
    (hleg : legendreSym p (ℓ : ℤ) = -1) :
    ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)) := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Fintype (NumberField.RingOfIntegers K ⧸ w.asIdeal) := Fintype.ofFinite _
  let _ : Field (NumberField.RingOfIntegers K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hcard : Fintype.card (NumberField.RingOfIntegers K ⧸ w.asIdeal) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hnorm
  have hp_prime : Nat.Prime p := Fact.out
  have hp0 : ((p : ℕ) : NumberField.RingOfIntegers K ⧸ w.asIdeal) = 0 := by
    change Ideal.Quotient.mk w.asIdeal (p : NumberField.RingOfIntegers K) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hwp
  have hchar : CharP (NumberField.RingOfIntegers K ⧸ w.asIdeal) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn0
      by_contra hndvd
      have hcop : Nat.Coprime p n := hp_prime.coprime_iff_not_dvd.mpr hndvd
      have hbez := Nat.gcd_eq_gcd_ab p n
      rw [hcop.gcd_eq_one] at hbez
      have hcast := congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K ⧸ w.asIdeal) hbez
      simp [hp0, hn0] at hcast
    · rintro ⟨k, rfl⟩
      simp [hp0]
  let φ : ZMod p →+* (NumberField.RingOfIntegers K ⧸ w.asIdeal) :=
    ZMod.castHom (dvd_refl p) (NumberField.RingOfIntegers K ⧸ w.asIdeal)
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card, hcard]⟩
  let e : ZMod p ≃+* (NumberField.RingOfIntegers K ⧸ w.asIdeal) := RingEquiv.ofBijective φ hφ_bij
  intro hsq
  have hsq_zmod : IsSquare ((ℓ : ℤ) : ZMod p) := by
    rcases hsq with ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← hy]
    simp [e, φ]
  have hnot : ¬ IsSquare ((ℓ : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  exact hnot hsq_zmod

end SemilocalSevenVar

/-! ## Section 5: Self-Contained Pure-Mathlib `ℤ ⊂ ℤ[ζ₃]` via `E² - 2 F² = 0` -/

section EisensteinDenef

/-- The ring of Eisenstein integers `ℤ[ζ₃] = {a + b ζ₃ | a, b ∈ ℤ}` with `ζ₃² + ζ₃ + 1 = 0`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] lemma add_re (x y : EisensteinInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : EisensteinInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : EisensteinInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : EisensteinInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : EisensteinInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : EisensteinInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : EisensteinInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : EisensteinInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : CommRing EisensteinInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- The primitive cube root of unity `ζ₃ ∈ ℤ[ζ₃]`. -/
def zeta : EisensteinInt := ⟨0, 1⟩

lemma zeta_sq_add_zeta_add_one : zeta ^ 2 + zeta + 1 = 0 := by
  ext <;> simp [zeta, sq]

@[simp] lemma natCast_re (n : ℕ) : ((n : EisensteinInt)).re = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] lemma natCast_im (n : ℕ) : ((n : EisensteinInt)).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] lemma intCast_re (n : ℤ) : ((n : EisensteinInt)).re = n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]; omega

@[simp] lemma intCast_im (n : ℤ) : ((n : EisensteinInt)).im = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]

lemma exists_intCast_iff (z : EisensteinInt) : (∃ n : ℤ, z = (n : EisensteinInt)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨n, rfl⟩; simp
  · intro h; exact ⟨z.re, by ext <;> simp [h]⟩

/-- The Eisenstein norm `N(a + b ζ₃) = a² - a b + b²`. -/
def nrm (z : EisensteinInt) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

lemma nrm_mul (z w : EisensteinInt) : nrm (z * w) = nrm z * nrm w := by
  simp only [nrm, mul_re, mul_im]; ring

lemma nrm_sq (z : EisensteinInt) : nrm (z ^ 2) = nrm z ^ 2 := by
  rw [sq, nrm_mul, sq]

lemma nrm_parallelogram (z w : EisensteinInt) :
    nrm (z - w) + nrm (z + w) = 2 * nrm z + 2 * nrm w := by
  simp only [nrm, sub_re, sub_im, add_re, add_im]; ring

lemma four_nrm (z : EisensteinInt) : 4 * nrm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  unfold nrm; ring

lemma nrm_nonneg (z : EisensteinInt) : 0 ≤ nrm z := by
  have := four_nrm z; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma nrm_eq_zero_iff (z : EisensteinInt) : nrm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_nrm z
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by rw [him] at h4; nlinarith [sq_nonneg (2 * z.re)]
    ext <;> simp [hre, him]
  · rintro rfl; simp [nrm]

@[simp] lemma nrm_intCast (n : ℤ) : nrm (n : EisensteinInt) = n ^ 2 := by
  simp [nrm]

lemma nrm_one : nrm (1 : EisensteinInt) = 1 := by simp [nrm]

lemma nrm_two : nrm (2 : EisensteinInt) = 4 := by
  simp [nrm, show (2 : EisensteinInt).re = 2 from rfl, show (2 : EisensteinInt).im = 0 from rfl]

lemma nrm_two_mul_add_one (x : EisensteinInt) :
    nrm (2 * x + 1) = (2 * x.re + 1 - x.im) ^ 2 + 3 * x.im ^ 2 := by
  simp only [nrm, add_re, add_im, mul_re, mul_im, one_re, one_im,
    show (2 : EisensteinInt).re = 2 from rfl, show (2 : EisensteinInt).im = 0 from rfl]
  ring

instance : Nontrivial EisensteinInt := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn := congrArg nrm h
    rw [nrm_mul, (nrm_eq_zero_iff 0).mpr rfl] at hn
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((nrm_eq_zero_iff a).mp ha)
    · exact Or.inr ((nrm_eq_zero_iff b).mp hb)

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain EisensteinInt

/-- `2` is inert in `ℤ[ζ₃]`: if `2 ∣ z²` then `2 ∣ z`. -/
lemma two_dvd_of_two_dvd_sq {z : EisensteinInt} (h : (2 : EisensteinInt) ∣ z ^ 2) :
    (2 : EisensteinInt) ∣ z := by
  rcases h with ⟨w, hw⟩
  have hre := congrArg EisensteinInt.re hw
  have him := congrArg EisensteinInt.im hw
  simp only [sq, mul_re, mul_im, show (2 : EisensteinInt).re = 2 from rfl,
    show (2 : EisensteinInt).im = 0 from rfl] at hre him
  have him_even : Even z.im := by
    have : Even (z.im ^ 2) := ⟨z.re * z.im - w.im, by linear_combination -him⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨b, hb⟩ := him_even
  have hre_even : Even z.re := by
    have : Even (z.re ^ 2) := ⟨2 * b ^ 2 + w.re, by rw [hb] at hre; linear_combination hre⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨a, ha⟩ := hre_even
  refine ⟨⟨a, b⟩, ?_⟩
  ext <;> simp [ha, hb, show (2 : EisensteinInt).re = 2 from rfl,
    show (2 : EisensteinInt).im = 0 from rfl] <;> ring

/-- Infinite descent in `ℤ[ζ₃]`: `E² - 2 F² = 0 → E = 0 ∧ F = 0` (since `√2 ∉ ℚ(ζ₃)`). -/
lemma eq_zero_of_sq_eq_two_mul_sq_aux :
    ∀ (k : ℕ) (E F : EisensteinInt), (nrm F).toNat ≤ k → E ^ 2 = 2 * F ^ 2 → E = 0 ∧ F = 0 := by
  intro k
  induction k with
  | zero =>
    intro E F hk h
    have hF0 : nrm F = 0 := by have := nrm_nonneg F; omega
    have hF : F = 0 := (nrm_eq_zero_iff F).mp hF0
    subst hF
    rw [zero_pow (by norm_num), mul_zero] at h
    exact ⟨eq_zero_of_pow_eq_zero h, rfl⟩
  | succ k ih =>
    intro E F hk h
    by_cases hF : F = 0
    · subst hF
      rw [zero_pow (by norm_num), mul_zero] at h
      exact ⟨eq_zero_of_pow_eq_zero h, rfl⟩
    · have hE2 : (2 : EisensteinInt) ∣ E ^ 2 := ⟨F ^ 2, h⟩
      obtain ⟨E', rfl⟩ := two_dvd_of_two_dvd_sq hE2
      have hF2 : F ^ 2 = 2 * E' ^ 2 := by
        have h2ne : (2 : EisensteinInt) ≠ 0 := by decide
        have : 2 * (F ^ 2 - 2 * E' ^ 2) = 0 := by linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
      obtain ⟨F', rfl⟩ := two_dvd_of_two_dvd_sq ⟨E' ^ 2, hF2⟩
      have hnext : E' ^ 2 = 2 * F' ^ 2 := by
        have h2ne : (2 : EisensteinInt) ≠ 0 := by decide
        have : 2 * (E' ^ 2 - 2 * F' ^ 2) = 0 := by linear_combination -hF2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
      have hnrmF : nrm (2 * F') = 4 * nrm F' := by
        rw [nrm_mul, nrm_two]
      have hpos : 0 < nrm (2 * F') := by
        have hne : nrm (2 * F') ≠ 0 := fun h0 => hF ((nrm_eq_zero_iff _).mp h0)
        have hnn := nrm_nonneg (2 * F')
        omega
      have hlt : (nrm F').toNat ≤ k := by
        have hnn := nrm_nonneg F'
        omega
      obtain ⟨hE'0, hF'0⟩ := ih E' F' hlt hnext
      exact ⟨by simp [hE'0], by simp [hF'0]⟩

theorem eq_zero_of_sq_sub_two_mul_sq_eq_zero {E F : EisensteinInt}
    (h : E ^ 2 - 2 * F ^ 2 = 0) : E = 0 ∧ F = 0 :=
  eq_zero_of_sq_eq_two_mul_sq_aux (nrm F).toNat E F le_rfl (sub_eq_zero.mp h)

/-- Helper: in `ℤ[ζ₃]`, no element satisfies `Y² = -1` (so `nrm (1 - Y²) < 4` for every unit `Y`). -/
lemma sq_ne_neg_one (Y : EisensteinInt) : Y ^ 2 ≠ -1 := by
  intro h
  have hre := congrArg EisensteinInt.re h
  have him := congrArg EisensteinInt.im h
  simp only [sq, mul_re, mul_im, neg_re, neg_im, one_re, one_im] at hre him
  have hfac : Y.im * (2 * Y.re - Y.im) = 0 := by linear_combination him
  rcases mul_eq_zero.mp hfac with hi0 | h2r
  · rw [hi0] at hre; nlinarith [sq_nonneg Y.re]
  · have : Y.im = 2 * Y.re := by linarith
    rw [this] at hre
    have h3 : 3 * Y.re ^ 2 = 1 := by linarith
    rcases eq_or_ne Y.re 0 with h0 | hne
    · simp [h0] at h3
    · have : 1 ≤ Y.re ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
      nlinarith

lemma nrm_one_sub_sq_lt_four_of_nrm_eq_one {Y : EisensteinInt} (hY : nrm Y = 1) :
    nrm (1 - Y ^ 2) < 4 := by
  set Z := Y ^ 2
  have hZ : nrm Z = 1 := by dsimp [Z]; rw [nrm_sq, hY, one_pow]
  have h4Z := four_nrm Z
  rw [hZ] at h4Z
  have h1Z : nrm (1 - Z) = 2 - (2 * Z.re - Z.im) := by
    simp only [nrm, sub_re, sub_im, one_re, one_im]
    have : Z.re ^ 2 - Z.re * Z.im + Z.im ^ 2 = 1 := hZ
    linear_combination this
  have hgt : -2 < 2 * Z.re - Z.im := by
    by_contra hle
    push Not at hle
    have heq : 2 * Z.re - Z.im = -2 := by nlinarith [sq_nonneg Z.im]
    have him0 : Z.im = 0 := by rw [heq] at h4Z; nlinarith [sq_nonneg Z.im]
    have hre_neg1 : Z.re = -1 := by omega
    apply sq_ne_neg_one Y
    ext <;> simp [Z, hre_neg1, him0]
  omega

/-- **Pell Descent over `ℤ[ζ₃]`**:
For every integer `a ≥ 2`, every solution `(X, Y) ∈ ℤ[ζ₃]²` of `X² - (a² - 1) Y² = 1`
lies in `ℤ²`. Pure-integer norm descent (zero reals, zero square roots). -/
lemma pell_descent_aux (a : ℤ) (ha : 2 ≤ a) :
    ∀ (k : ℕ) (X Y : EisensteinInt),
      (nrm Y).toNat ≤ k →
      X ^ 2 - ((a ^ 2 - 1 : ℤ) : EisensteinInt) * Y ^ 2 = 1 →
      X.im = 0 ∧ Y.im = 0 := by
  intro k
  induction k with
  | zero =>
    intro X Y hk h
    have hY0 : Y = 0 := (nrm_eq_zero_iff Y).mp (by have := nrm_nonneg Y; omega)
    subst hY0
    rw [zero_pow (by norm_num), mul_zero, sub_zero] at h
    have hfac : (X - 1) * (X + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : X = 1 := sub_eq_zero.mp h1; simp [this]
    · have : X = -1 := eq_neg_of_add_eq_zero_left h2; simp [this]
  | succ k ih =>
    intro X Y hk h
    by_cases hY0 : Y = 0
    · subst hY0
      rw [zero_pow (by norm_num), mul_zero, sub_zero] at h
      have hfac : (X - 1) * (X + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have : X = 1 := sub_eq_zero.mp h1; simp [this]
      · have : X = -1 := eq_neg_of_add_eq_zero_left h2; simp [this]
    · have hY_pos : 1 ≤ nrm Y := by
        have hne : nrm Y ≠ 0 := fun h0 => hY0 ((nrm_eq_zero_iff Y).mp h0)
        have hnn := nrm_nonneg Y
        omega
      set aE : EisensteinInt := (a : EisensteinInt)
      set dE : EisensteinInt := ((a ^ 2 - 1 : ℤ) : EisensteinInt)
      have hdE : dE = aE ^ 2 - 1 := by dsimp [dE, aE]; push_cast; ring
      have hdE_im : dE.im = 0 := intCast_im (a ^ 2 - 1)
      have hprod : (X - aE * Y) * (X + aE * Y) = 1 - Y ^ 2 := by
        have h' : X ^ 2 - (aE ^ 2 - 1) * Y ^ 2 = 1 := by rwa [← hdE]
        linear_combination h'
      have hnprod : nrm (X - aE * Y) * nrm (X + aE * Y) = nrm (1 - Y ^ 2) := by
        rw [← nrm_mul, hprod]
      have hpara : nrm (X - aE * Y) + nrm (X + aE * Y) = 2 * nrm X + 2 * a ^ 2 * nrm Y := by
        have hp := nrm_parallelogram X (aE * Y)
        rw [nrm_mul, nrm_intCast] at hp
        linarith
      have hbound : nrm (1 - Y ^ 2) < a ^ 2 * nrm Y ^ 2 := by
        by_cases hY1 : nrm Y = 1
        · have hlt4 := nrm_one_sub_sq_lt_four_of_nrm_eq_one hY1
          rw [hY1]; nlinarith
        · have hY2 : 2 ≤ nrm Y := by omega
          have hp2 := nrm_parallelogram (1 : EisensteinInt) (Y ^ 2)
          rw [nrm_one, nrm_sq] at hp2
          have hle : nrm (1 - Y ^ 2) ≤ 2 + 2 * nrm Y ^ 2 := by
            have := nrm_nonneg (1 + Y ^ 2)
            linarith
          have ha4 : 4 ≤ a ^ 2 := by nlinarith
          have hy4 : 4 ≤ nrm Y ^ 2 := by nlinarith
          nlinarith
      have hmax_ge : a ^ 2 * nrm Y ≤ max (nrm (X - aE * Y)) (nrm (X + aE * Y)) := by
        have := nrm_nonneg X
        have h1 : nrm (X - aE * Y) ≤ max (nrm (X - aE * Y)) (nrm (X + aE * Y)) := le_max_left _ _
        have h2 : nrm (X + aE * Y) ≤ max (nrm (X - aE * Y)) (nrm (X + aE * Y)) := le_max_right _ _
        linarith
      by_cases hcmp : nrm (X - aE * Y) ≤ nrm (X + aE * Y)
      · let X' : EisensteinInt := aE * X - dE * Y
        let Y' : EisensteinInt := aE * Y - X
        have hY'_nrm : nrm Y' = nrm (X - aE * Y) := by
          have : Y' = -(X - aE * Y) := by dsimp [Y']; ring
          rw [this]; simp [nrm]; ring
        have hlt_nrm : nrm Y' < nrm Y := by
          have hmax : max (nrm (X - aE * Y)) (nrm (X + aE * Y)) = nrm (X + aE * Y) :=
            max_eq_right hcmp
          rw [hmax] at hmax_ge
          have hmul_le : nrm Y' * (a ^ 2 * nrm Y) ≤ nrm (1 - Y ^ 2) := by
            rw [hY'_nrm, ← hnprod]
            exact mul_le_mul_of_nonneg_left hmax_ge (nrm_nonneg _)
          nlinarith
        have hP' : X' ^ 2 - dE * Y' ^ 2 = 1 := by
          dsimp [X', Y']
          have h' : X ^ 2 - (aE ^ 2 - 1) * Y ^ 2 = 1 := by rwa [← hdE]
          rw [hdE]
          linear_combination h'
        have hle_k : (nrm Y').toNat ≤ k := by have := nrm_nonneg Y'; omega
        obtain ⟨hX'im, hY'im⟩ := ih X' Y' hle_k hP'
        have hX_rec : X = aE * X' + dE * Y' := by
          dsimp [X', Y']; rw [hdE]; ring
        have hY_rec : Y = aE * Y' + X' := by
          dsimp [X', Y']; rw [hdE]; ring
        constructor
        · rw [hX_rec]; simp [aE, hdE_im, hX'im, hY'im]
        · rw [hY_rec]; simp [aE, hX'im, hY'im]
      · let X' : EisensteinInt := aE * X + dE * Y
        let Y' : EisensteinInt := aE * Y + X
        have hY'_nrm : nrm Y' = nrm (X + aE * Y) := by
          have : Y' = X + aE * Y := by dsimp [Y']; ring
          rw [this]
        have hlt_nrm : nrm Y' < nrm Y := by
          have hmax : max (nrm (X - aE * Y)) (nrm (X + aE * Y)) = nrm (X - aE * Y) :=
            max_eq_left (le_of_not_ge hcmp)
          rw [hmax] at hmax_ge
          have hmul_le : nrm Y' * (a ^ 2 * nrm Y) ≤ nrm (1 - Y ^ 2) := by
            rw [hY'_nrm, ← hnprod, mul_comm (nrm (X - aE * Y))]
            exact mul_le_mul_of_nonneg_left hmax_ge (nrm_nonneg _)
          nlinarith
        have hP' : X' ^ 2 - dE * Y' ^ 2 = 1 := by
          dsimp [X', Y']
          have h' : X ^ 2 - (aE ^ 2 - 1) * Y ^ 2 = 1 := by rwa [← hdE]
          rw [hdE]
          linear_combination h'
        have hle_k : (nrm Y').toNat ≤ k := by have := nrm_nonneg Y'; omega
        obtain ⟨hX'im, hY'im⟩ := ih X' Y' hle_k hP'
        have hX_rec : X = aE * X' - dE * Y' := by
          dsimp [X', Y']; rw [hdE]; ring
        have hY_rec : Y = aE * Y' - X' := by
          dsimp [X', Y']; rw [hdE]; ring
        constructor
        · rw [hX_rec]; simp [aE, hdE_im, hX'im, hY'im]
        · rw [hY_rec]; simp [aE, hX'im, hY'im]

theorem pell_unit_in_Z (a : ℤ) (ha : 2 ≤ a) (X Y : EisensteinInt)
    (h : X ^ 2 - ((a ^ 2 - 1 : ℤ) : EisensteinInt) * Y ^ 2 = 1) :
    X.im = 0 ∧ Y.im = 0 :=
  pell_descent_aux a ha (nrm Y).toNat X Y le_rfl h

/-- Two-term linear recurrence for `(U_j(a), V_j(a)) = T_a^j (1, 0)`. -/
def pellPair (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (a * (pellPair a j).1 + (a ^ 2 - 1) * (pellPair a j).2,
              (pellPair a j).1 + a * (pellPair a j).2)

lemma pellPair_norm (a : ℤ) (j : ℕ) :
    (pellPair a j).1 ^ 2 - (a ^ 2 - 1) * (pellPair a j).2 ^ 2 = 1 := by
  induction j with
  | zero => simp [pellPair]
  | succ j ih =>
    simp only [pellPair]
    linear_combination ih

lemma pellPair_pos (a : ℤ) (ha : 2 ≤ a) (j : ℕ) :
    1 ≤ (pellPair a j).1 ∧ 0 ≤ (pellPair a j).2 := by
  induction j with
  | zero => simp [pellPair]
  | succ j ih =>
    simp only [pellPair]
    have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith
    constructor
    · nlinarith [mul_nonneg ha2 ih.2]
    · nlinarith

lemma pellPair_snd_pos (a : ℤ) (ha : 2 ≤ a) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ (pellPair a j).2 := by
  cases j with
  | zero => omega
  | succ j =>
    have ⟨h1, h2⟩ := pellPair_pos a ha j
    simp only [pellPair]
    nlinarith

lemma pellPair_add (a : ℤ) (i k : ℕ) :
    (pellPair a (i + k)).1 =
      (pellPair a i).1 * (pellPair a k).1 + (a ^ 2 - 1) * (pellPair a i).2 * (pellPair a k).2 ∧
    (pellPair a (i + k)).2 =
      (pellPair a i).1 * (pellPair a k).2 + (pellPair a i).2 * (pellPair a k).1 := by
  induction k with
  | zero => simp [pellPair]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [pellPair, ih.1, ih.2]
    constructor <;> ring

lemma pellPair_sub_snd (a : ℤ) (i k : ℕ) :
    (pellPair a k).2 =
      (pellPair a i).1 * (pellPair a (i + k)).2 - (pellPair a i).2 * (pellPair a (i + k)).1 := by
  have hadd := pellPair_add a i k
  have hnorm := pellPair_norm a i
  rw [hadd.1, hadd.2]
  linear_combination -(pellPair a k).2 * hnorm

lemma pellPair_cong (a : ℤ) (j : ℕ) :
    (a - 1) ∣ ((pellPair a j).1 - 1) ∧ (a - 1) ∣ ((pellPair a j).2 - (j : ℤ)) := by
  induction j with
  | zero => simp [pellPair]
  | succ j ih =>
    rcases ih with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    simp only [pellPair]
    constructor
    · refine ⟨a * p + 1 + (a + 1) * (pellPair a j).2, ?_⟩
      linear_combination a * hp
    · refine ⟨p + q + (pellPair a j).2, ?_⟩
      push_cast
      linear_combination hp + hq

/-- Pigeonhole modulo `M ≥ 1`: there exists `k ≥ 1` with `M ∣ (pellPair 2 k).2`. -/
lemma exists_pellPair_two_dvd (M : ℕ) (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ (M : ℤ) ∣ (pellPair 2 k).2 := by
  have : NeZero M := ⟨by omega⟩
  let f : Fin (M * M + 1) → ZMod M × ZMod M :=
    fun i => (((pellPair 2 i.1).1 : ZMod M), ((pellPair 2 i.1).2 : ZMod M))
  have hlt : Fintype.card (ZMod M × ZMod M) < Fintype.card (Fin (M * M + 1)) := by
    simp [ZMod.card]
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfij.symm hval_ne.symm (by omega)
  let k : ℕ := j.1 - i.1
  have hk1 : 1 ≤ k := by omega
  have hik : i.1 + k = j.1 := by omega
  refine ⟨k, hk1, ?_⟩
  have hsub := pellPair_sub_snd 2 i.1 k
  rw [hik] at hsub
  have hmod1 : ((pellPair 2 i.1).1 : ZMod M) = ((pellPair 2 j.1).1 : ZMod M) :=
    congrArg Prod.fst hfij
  have hmod2 : ((pellPair 2 i.1).2 : ZMod M) = ((pellPair 2 j.1).2 : ZMod M) :=
    congrArg Prod.snd hfij
  have hzero : ((pellPair 2 k).2 : ZMod M) = 0 := by
    rw [hsub]
    push_cast
    rw [hmod1, hmod2, mul_comm, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hzero

/-- Every nonzero integer `Q` factors as `(2 u + 1) * (3 v + 1)` with `u, v ∈ ℤ`. -/
lemma exists_factor_two_three {Q : ℤ} (hQ : Q ≠ 0) :
    ∃ u v : ℤ, Q = (2 * u + 1) * (3 * v + 1) := by
  obtain ⟨r, w, ⟨m, hm⟩, hrw⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hQ)
  have hdvd3 : (3 : ℤ) ∣ (-2 : ℤ) ^ r - 1 := by
    have h := sub_dvd_pow_sub_pow (-2 : ℤ) 1 r
    rw [one_pow] at h
    rcases h with ⟨c, hc⟩
    exact ⟨-c, by linear_combination hc⟩
  obtain ⟨v, hv⟩ := hdvd3
  have hneg2 : (-2 : ℤ) ^ r = 3 * v + 1 := by linarith
  have hpow : (-1 : ℤ) ^ r * (-2 : ℤ) ^ r = (2 : ℤ) ^ r := by
    rw [← mul_pow]; norm_num
  have hQabs : (Q.natAbs : ℤ) = (2 : ℤ) ^ r * (2 * (m : ℤ) + 1) := by
    rw [hrw, hm]; push_cast; ring
  have hodd : ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ u : ℤ, s * (2 * (m : ℤ) + 1) = 2 * u + 1 := by
    rintro s (rfl | rfl)
    · exact ⟨m, by ring⟩
    · exact ⟨-(m : ℤ) - 1, by ring⟩
  have hsign : (-1 : ℤ) ^ r = 1 ∨ (-1 : ℤ) ^ r = -1 := neg_one_pow_eq_or ℤ r
  rcases Int.natAbs_eq Q with hpos | hneg
  · obtain ⟨u, hu⟩ := hodd ((-1 : ℤ) ^ r) hsign
    refine ⟨u, v, ?_⟩
    rw [hpos, hQabs, ← hpow, hneg2]
    linear_combination (3 * v + 1) * hu
  · have hsign' : -((-1 : ℤ) ^ r) = 1 ∨ -((-1 : ℤ) ^ r) = -1 := by
      rcases hsign with h | h <;> [right; left] <;> omega
    obtain ⟨u, hu⟩ := hodd (-((-1 : ℤ) ^ r)) hsign'
    refine ⟨u, v, ?_⟩
    have hQeq : Q = -(Q.natAbs : ℤ) := by linarith
    rw [hQeq, hQabs, ← hpow, hneg2]
    linear_combination (3 * v + 1) * hu

/-- The explicit 5-unknown polynomial `E² - 2 F²` defining `ℤ ⊂ ℤ[ζ₃]`, where:
- `L = (2x + 1)(2u + 1)(3v + 1)`
- `E = s² - 3 L² - 1`
- `F = t² - ((1 + L²)² - 1)(x + L h)² - 1`. -/
def eisensteinDefPoly (x u v h s t : EisensteinInt) : EisensteinInt :=
  let L := (2 * x + 1) * (2 * u + 1) * (3 * v + 1)
  let E := s ^ 2 - 3 * L ^ 2 - 1
  let F := t ^ 2 - ((1 + L ^ 2) ^ 2 - 1) * (x + L * h) ^ 2 - 1
  E ^ 2 - 2 * F ^ 2

/-- The same 5-unknown defining polynomial packaged explicitly as `MvPolynomial (Fin 6) ℤ`. -/
noncomputable def eisensteinDefMvPoly : MvPolynomial (Fin 6) ℤ :=
  let x := MvPolynomial.X (0 : Fin 6)
  let u := MvPolynomial.X (1 : Fin 6)
  let v := MvPolynomial.X (2 : Fin 6)
  let h := MvPolynomial.X (3 : Fin 6)
  let s := MvPolynomial.X (4 : Fin 6)
  let t := MvPolynomial.X (5 : Fin 6)
  let L := (2 * x + 1) * (2 * u + 1) * (3 * v + 1)
  let E := s ^ 2 - 3 * L ^ 2 - 1
  let F := t ^ 2 - ((1 + L ^ 2) ^ 2 - 1) * (x + L * h) ^ 2 - 1
  E ^ 2 - 2 * F ^ 2

lemma eval_eisensteinDefMvPoly (x u v h s t : EisensteinInt) :
    MvPolynomial.eval₂ (Int.castRingHom EisensteinInt) ![x, u, v, h, s, t]
      eisensteinDefMvPoly = eisensteinDefPoly x u v h s t := by
  simp only [eisensteinDefMvPoly, eisensteinDefPoly]
  simp

lemma two_mul_add_one_ne_zero (z : EisensteinInt) : 2 * z + 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [add_re, mul_re, one_re, zero_re,
    show (2 : EisensteinInt).re = 2 from rfl, show (2 : EisensteinInt).im = 0 from rfl] at this
  omega

lemma three_mul_add_one_ne_zero (z : EisensteinInt) : 3 * z + 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [add_re, mul_re, one_re, zero_re,
    show (3 : EisensteinInt).re = 3 from rfl, show (3 : EisensteinInt).im = 0 from rfl] at this
  omega

/-- **Self-Contained Pure-Mathlib `ℤ ⊂ ℤ[ζ₃]` via `E² - 2 F² = 0` (`eisenstein_pell_Z_diophantine`)**:
An Eisenstein integer `x ∈ ℤ[ζ₃]` is a rational integer if and only if there exist 5 unknowns
`u, v, h, s, t ∈ ℤ[ζ₃]` with `eisensteinDefPoly x u v h s t = 0`. -/
theorem eisenstein_pell_Z_diophantine (x : EisensteinInt) :
    (∃ n : ℤ, x = (n : EisensteinInt)) ↔
      ∃ u v h s t : EisensteinInt, eisensteinDefPoly x u v h s t = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    set M : ℕ := (2 * m + 1).natAbs
    have hM1 : 1 ≤ M := by
      have : 2 * m + 1 ≠ 0 := by omega
      exact Int.natAbs_pos.mpr this
    obtain ⟨k, hk1, hMdvd⟩ := exists_pellPair_two_dvd M hM1
    set L_Z : ℤ := (pellPair 2 k).2
    set s_Z : ℤ := (pellPair 2 k).1
    have hL_pos : 1 ≤ L_Z := pellPair_snd_pos 2 (by norm_num) hk1
    have h2m_dvd : (2 * m + 1 : ℤ) ∣ L_Z := by
      have : (2 * m + 1 : ℤ) ∣ (M : ℤ) := Int.dvd_natAbs_self
      exact dvd_trans this hMdvd
    obtain ⟨Q, hQ⟩ := h2m_dvd
    have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; omega
    obtain ⟨u_Z, v_Z, huv⟩ := exists_factor_two_three hQ0
    have hL_eq : L_Z = (2 * m + 1) * (2 * u_Z + 1) * (3 * v_Z + 1) := by
      rw [hQ, huv]; ring
    have hE_Z : s_Z ^ 2 - 3 * L_Z ^ 2 - 1 = 0 := by
      have hn := pellPair_norm 2 k
      dsimp [s_Z, L_Z]; linear_combination hn
    set a_Z : ℤ := 1 + L_Z ^ 2
    let j : ℕ := (m + L_Z * (m.natAbs : ℤ)).toNat
    have hj_nonneg : 0 ≤ m + L_Z * (m.natAbs : ℤ) := by
      have h1 : (m.natAbs : ℤ) ≤ L_Z * (m.natAbs : ℤ) :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) hL_pos
      have h2 : -m ≤ (m.natAbs : ℤ) := by omega
      linarith
    have hj_cast : (j : ℤ) = m + L_Z * (m.natAbs : ℤ) := Int.toNat_of_nonneg hj_nonneg
    obtain ⟨-, hdvd_V⟩ := pellPair_cong a_Z j
    have hL_dvd_a : L_Z ∣ (a_Z - 1) := ⟨L_Z, by dsimp [a_Z]; ring⟩
    have hL_dvd_Vm : L_Z ∣ ((pellPair a_Z j).2 - m) := by
      have h1 : L_Z ∣ ((pellPair a_Z j).2 - (j : ℤ)) := dvd_trans hL_dvd_a hdvd_V
      rw [hj_cast] at h1
      rcases h1 with ⟨r, hr⟩
      exact ⟨r + (m.natAbs : ℤ), by linear_combination hr⟩
    obtain ⟨h_Z, hh_Z⟩ := hL_dvd_Vm
    have hV_eq : (pellPair a_Z j).2 = m + L_Z * h_Z := by linarith
    set t_Z : ℤ := (pellPair a_Z j).1
    have hF_Z : t_Z ^ 2 - ((1 + L_Z ^ 2) ^ 2 - 1) * (m + L_Z * h_Z) ^ 2 - 1 = 0 := by
      have hn := pellPair_norm a_Z j
      rw [hV_eq] at hn
      dsimp [t_Z, a_Z] at hn ⊢
      linear_combination hn
    refine ⟨(u_Z : EisensteinInt), (v_Z : EisensteinInt), (h_Z : EisensteinInt),
      (s_Z : EisensteinInt), (t_Z : EisensteinInt), ?_⟩
    unfold eisensteinDefPoly
    dsimp only
    have hL_cast : (2 * (m : EisensteinInt) + 1) * (2 * (u_Z : EisensteinInt) + 1) *
        (3 * (v_Z : EisensteinInt) + 1) = (L_Z : EisensteinInt) := by
      have := congrArg (Int.cast : ℤ → EisensteinInt) hL_eq.symm
      push_cast at this
      exact this
    have hE_cast : (s_Z : EisensteinInt) ^ 2 - 3 * (L_Z : EisensteinInt) ^ 2 - 1 = 0 := by
      have := congrArg (Int.cast : ℤ → EisensteinInt) hE_Z
      push_cast at this
      exact this
    have hF_cast : (t_Z : EisensteinInt) ^ 2 -
        ((1 + (L_Z : EisensteinInt) ^ 2) ^ 2 - 1) *
          ((m : EisensteinInt) + (L_Z : EisensteinInt) * (h_Z : EisensteinInt)) ^ 2 - 1 = 0 := by
      have := congrArg (Int.cast : ℤ → EisensteinInt) hF_Z
      push_cast at this
      exact this
    rw [hL_cast, hE_cast, hF_cast]
    ring
  · rintro ⟨u, v, h, s, t, hpoly⟩
    unfold eisensteinDefPoly at hpoly
    set L : EisensteinInt := (2 * x + 1) * (2 * u + 1) * (3 * v + 1)
    set E : EisensteinInt := s ^ 2 - 3 * L ^ 2 - 1
    set F : EisensteinInt := t ^ 2 - ((1 + L ^ 2) ^ 2 - 1) * (x + L * h) ^ 2 - 1
    obtain ⟨hE0, hF0⟩ := eq_zero_of_sq_sub_two_mul_sq_eq_zero hpoly
    have hE_pell : s ^ 2 - ((2 ^ 2 - 1 : ℤ) : EisensteinInt) * L ^ 2 = 1 := by
      have : s ^ 2 - 3 * L ^ 2 - 1 = 0 := hE0
      norm_num
      linear_combination this
    obtain ⟨_, hL_im⟩ := pell_unit_in_Z 2 (by norm_num) s L hE_pell
    obtain ⟨L_Z, hL_Z⟩ := (exists_intCast_iff L).mpr hL_im
    have hL_ne : L ≠ 0 := by
      dsimp [L]
      exact mul_ne_zero (mul_ne_zero (two_mul_add_one_ne_zero x) (two_mul_add_one_ne_zero u))
        (three_mul_add_one_ne_zero v)
    have hLZ_ne : L_Z ≠ 0 := by
      intro h0; apply hL_ne; rw [hL_Z, h0]; rfl
    have ha_ge : 2 ≤ 1 + L_Z ^ 2 := by nlinarith [sq_pos_of_ne_zero hLZ_ne]
    have hF_pell : t ^ 2 - (((1 + L_Z ^ 2) ^ 2 - 1 : ℤ) : EisensteinInt) * (x + L * h) ^ 2 = 1 := by
      have hcast : (((1 + L_Z ^ 2) ^ 2 - 1 : ℤ) : EisensteinInt) = (1 + L ^ 2) ^ 2 - 1 := by
        rw [hL_Z]; push_cast; ring
      rw [hcast]
      have : t ^ 2 - ((1 + L ^ 2) ^ 2 - 1) * (x + L * h) ^ 2 - 1 = 0 := hF0
      linear_combination this
    obtain ⟨_, hxLh_im⟩ := pell_unit_in_Z (1 + L_Z ^ 2) ha_ge t (x + L * h) hF_pell
    have hx_im_eq : x.im + L_Z * h.im = 0 := by
      rw [hL_Z] at hxLh_im
      simpa [add_im, mul_im, intCast_re, intCast_im] using hxLh_im
    have hfac_ne : (2 * u + 1) * (3 * v + 1) ≠ 0 :=
      mul_ne_zero (two_mul_add_one_ne_zero u) (three_mul_add_one_ne_zero v)
    have hfac_nrm : 1 ≤ nrm ((2 * u + 1) * (3 * v + 1)) := by
      have hne : nrm ((2 * u + 1) * (3 * v + 1)) ≠ 0 :=
        fun h0 => hfac_ne ((nrm_eq_zero_iff _).mp h0)
      have hnn := nrm_nonneg ((2 * u + 1) * (3 * v + 1))
      omega
    have hnrm_le : nrm (2 * x + 1) ≤ L_Z ^ 2 := by
      have hLfac : L = (2 * x + 1) * ((2 * u + 1) * (3 * v + 1)) := by dsimp [L]; ring
      have hn : nrm L = nrm (2 * x + 1) * nrm ((2 * u + 1) * (3 * v + 1)) := by
        rw [hLfac, nrm_mul]
      rw [hL_Z, nrm_intCast] at hn
      nlinarith [nrm_nonneg (2 * x + 1)]
    have h3im : 3 * x.im ^ 2 ≤ L_Z ^ 2 := by
      have := nrm_two_mul_add_one x
      nlinarith [sq_nonneg (2 * x.re + 1 - x.im)]
    have hhim0 : h.im = 0 := by
      have hxim : x.im = -(L_Z * h.im) := by linarith
      rw [hxim] at h3im
      have hLZ2 : 1 ≤ L_Z ^ 2 := by nlinarith [sq_pos_of_ne_zero hLZ_ne]
      have h3h : 3 * h.im ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hxim0 : x.im = 0 := by rw [hhim0, mul_zero, add_zero] at hx_im_eq; exact hx_im_eq
    exact (exists_intCast_iff x).mpr hxim0

/-- Polynomial-object version of `eisenstein_pell_Z_diophantine` using `eisensteinDefMvPoly`. -/
theorem eisenstein_pell_Z_diophantine_mvPoly (x : EisensteinInt) :
    (∃ n : ℤ, x = (n : EisensteinInt)) ↔
      ∃ u v h s t : EisensteinInt,
        MvPolynomial.eval₂ (Int.castRingHom EisensteinInt) ![x, u, v, h, s, t]
          eisensteinDefMvPoly = 0 := by
  simpa only [eval_eisensteinDefMvPoly] using eisenstein_pell_Z_diophantine x

end EisensteinInt

end EisensteinDenef

end AllFieldsH10.ExplicitSemilocalAndDenef
