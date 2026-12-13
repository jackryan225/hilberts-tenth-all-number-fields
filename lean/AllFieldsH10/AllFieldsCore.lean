import Mathlib

/-!
# Core all-fields H10 engine: `ℤ` is Diophantine in an ARBITRARY number field `K`

This file is self-contained over Mathlib (it imports nothing else) and makes no assumption
on the real or complex places of the base field. For an arbitrary field `K : Type` (a number field where
heights or DPRM are used) it provides:

* `IsDiophantine`, `weilHeight`, `projHeight`, `EisensteinInt`, `DPRM_REDiophantine`;
* `MarkedCarrierAllK K`: the marked CM curve `E_B : y² + B y = x³` over an extension `F ⊇ K`
  with `[F : K] ∈ {2, 4}`, `ζ₃ ∈ F`, `√s ∈ F` and the involution `σ` (`σ √s = -√s`, `σ ζ₃ = ζ₃`);
  `F` is automatically a totally complex number field when `K` is a number field;
* `ConcreteCMRankOneAllK`, `CMBasisAllK`, `CMCompatibleAllK`;
* the **general-degree Mahler bound** `finrank_mul_weilHeight_le_charpoly`
  (`[F:K] · h(x) ≤ ∑ h(cᵢ) + ½ log([F:K] + 1)` for every extension of number fields `F / K`),
  its `[F:K] = 2` and `[F:K] = 4` specializations and its arbitrary-lift form on a carrier;
* the Diophantine coding of `E_B(F)` over `K`, the interpretation of `(ℤ, +, ·)` on `ℤ · P`,
  the DPRM pullback and the §7 recognition assembly;
* **`natIntegers_isDiophantine_allK`**: from DPRM, a rank-one CM carrier, a `K`-Diophantine
  squaring relation on `Λ = [3]E_B(F)` and the recognition premise — both only required on
  CM-*compatible* bases — `ℤ` is Diophantine in `K`.

The sections between the header and the final section are the field-generic engine
(heights, Diophantine codings, interpretation of `ℤ`), stated over an arbitrary base field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AllFieldsH10.AllFieldsCore

open Classical in
/-- Absolute logarithmic Weil height `h(x)` on a number field `K`. -/
noncomputable def weilHeight (K : Type*) [Field K] [NumberField K] (x : K) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)

/-- Diophantine (positive-existential polynomial) definability of `P : K → Prop` over a field
`K`: a finite system of polynomials over `K` in `1 + m` variables whose solvability in `K^m`
characterizes `P x`. -/
def IsDiophantine {K : Type} [Field K] (P : K → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) K),
    ∀ x : K, P x ↔ ∃ y : Fin m → K, ∀ i : Fin k, MvPolynomial.eval (Fin.cons x y) (sys i) = 0

/-- The ring of Eisenstein integers `ℤ[ω]` where `ω = ζ_3` satisfies `ω^2 + ω + 1 = 0`.
Elements are represented uniquely as `re + im · ω` with `re, im : ℤ`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

/-- The primitive cube root of unity `ω = ζ_3` in `ℤ[ω]`. -/
def omega : EisensteinInt := ⟨0, 1⟩

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : IntCast EisensteinInt := ⟨fun n => ⟨n, 0⟩⟩
instance : NatCast EisensteinInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩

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
@[simp] lemma intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : EisensteinInt).re = (n : ℤ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ)
      omega
    · rfl

lemma omega_sq_add_omega_add_one : omega * omega + omega + 1 = 0 := by
  ext <;> decide

end EisensteinInt

/-- **Davis–Putnam–Robinson–Matiyasevich.** Every recursively enumerable set of tuples of
natural numbers is Diophantine, in the sense of Mathlib's `Dioph`. This is a *hypothesis* of
the theorems below (Mathlib does not prove it), never an axiom. -/
def DPRM_REDiophantine : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℕ)), REPred (fun v : Fin n → ℕ => v ∈ S) → Dioph S

/-- **The marked carrier over an arbitrary base field `K`.** The CM curve
`E_B : y² + B y = x³` over an extension `F ⊇ K` of degree `2` (when `ζ₃ ∈ K`) or `4`
(when `ζ₃ ∉ K`), in the presentation `F = K(ζ₃)(√s)`, with the involution `σ` of `F` fixing
`K(ζ₃)` and reversing `√s`. No hypothesis on the signature of `K`. -/
structure MarkedCarrierAllK (K : Type) [Field K] where
  F : Type
  [fieldF : Field F]
  [algKF : Algebra K F]
  /-- `[F : K] ∈ {2, 4}`. -/
  finrank_two_or_four : Module.finrank K F = 2 ∨ Module.finrank K F = 4
  /-- The curve coefficient. -/
  B : F
  B_ne_zero : B ≠ 0
  /-- Generators in the field presentation `F = K(√s, ζ₃)`. -/
  sqrtS : F
  zeta : F
  zeta_eq : zeta ^ 2 + zeta + 1 = 0
  /-- Conjugation fixing `K(ζ₃)` and reversing `√s`. -/
  sigma : F ≃ₐ[K] F
  sigma_sqrtS : sigma sqrtS = -sqrtS
  sigma_zeta : sigma zeta = zeta

attribute [instance] MarkedCarrierAllK.fieldF MarkedCarrierAllK.algKF

/-- The actual Weierstrass curve `y² + B y = x³`. -/
def MarkedCarrierAllK.curve {K : Type} [Field K] (E : MarkedCarrierAllK K) :
    WeierstrassCurve E.F := ⟨0, 0, E.B, 0, 0⟩

/-- Nonsingular `F`-rational points with Mathlib's group law. -/
abbrev MarkedCarrierAllK.points {K : Type} [Field K] (E : MarkedCarrierAllK K) :=
  E.curve.toAffine.Point

noncomputable instance MarkedCarrierAllK.pointsAddCommGroup {K : Type} [Field K]
    (E : MarkedCarrierAllK K) : AddCommGroup E.points := by
  classical
  exact inferInstanceAs (AddCommGroup E.curve.toAffine.Point)

/-- The coordinate formula for the CM action `[ζ](x,y) = (ζ x,y)`, including the point at
infinity. Both arguments are actual nonsingular curve points. -/
def MarkedCarrierAllK.CMCoordinates {K : Type} [Field K] (E : MarkedCarrierAllK K) :
    E.points → E.points → Prop
  | .zero, .zero => True
  | .some x y _, .some x' y' _ => x' = E.zeta * x ∧ y' = y
  | _, _ => False

/-- **A concrete rank-one CM basis of `Λ = [3]E_B(F)`.** The map `ℤ² → E_B(F)`,
`(a, b) ↦ a P + b Q`, is injective with image exactly `[3]E_B(F)`, and on every such point the
coordinate action of `ζ₃` is `(a, b) ↦ (-b, a - b)` (i.e. `Q = [ζ₃]P` and `ζ² + ζ + 1 = 0`). -/
def ConcreteCMRankOneAllK {K : Type} [Field K] (E : MarkedCarrierAllK K) : Prop :=
  ∃ P Q : E.points,
    P ≠ 0 ∧
    Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ∧
    (∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔
      ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) ∧
    ∀ a b : ℤ,
      E.CMCoordinates (a • P + b • Q) ((-b) • P + (a - b) • Q)

end AllFieldsH10.AllFieldsCore


/-! # Norm and characteristic polynomial under base change -/

section


/-! # Determinant norms after scalar extension and reduction

We put the new scalar ring on the left of the tensor product, so its algebra
structure is the standard one in mathlib.
-/

open scoped TensorProduct

namespace AllFieldsH10.AllFieldsCore.EtaleNorm

variable (R : Type*) {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable [Module.Free R B] [Module.Finite R B]

/-- Formation of the determinant norm commutes with any change of scalars. -/
theorem norm_baseChange (A : Type*) [CommRing A] [Algebra R A] (b : B) :
    Algebra.norm A ((1 : A) ⊗ₜ[R] b) = algebraMap R A (Algebra.norm R b) := by
  rw [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange,
    Algebra.norm_apply]

/-- All characteristic-polynomial coefficients of the distinguished lift descend
from the starting ring, including when the tensor product splits. -/
theorem charpoly_baseChange (A : Type*) [CommRing A] [Algebra R A] (b : B) :
    (Algebra.lmul A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b)).charpoly =
      (Algebra.lmul R B b).charpoly.map (algebraMap R A) := by
  rw [← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange]

/-- The same identity in any algebra model of the *whole* scalar extension. -/
theorem norm_baseChange_equiv {A D : Type*} [CommRing A] [Algebra R A]
    [CommRing D] [Algebra A D] (e : A ⊗[R] B ≃ₐ[A] D) (b : B) :
    Algebra.norm A (e ((1 : A) ⊗ₜ[R] b)) = algebraMap R A (Algebra.norm R b) := by
  rw [Algebra.norm_eq_of_algEquiv, norm_baseChange]

variable {R}

/-- Congruent elements of a finite free algebra have congruent norms. -/
theorem norm_sub_mem (I : Ideal R) (b c : B)
    (h : b - c ∈ I.map (algebraMap R B)) :
    Algebra.norm R b - Algebra.norm R c ∈ I := by
  let g : B →ₐ[R] (R ⧸ I) ⊗[R] B := Algebra.TensorProduct.includeRight
  have hker : I.map (algebraMap R B) ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change g (algebraMap R B r) = 0
    rw [g.commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) ((R ⧸ I) ⊗[R] B)]
    exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.mpr hr)).trans (map_zero _)
  have hg : g b = g c := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hker h
  apply Ideal.Quotient.eq.mp
  change algebraMap R (R ⧸ I) _ = algebraMap R (R ⧸ I) _
  rw [← norm_baseChange, ← norm_baseChange]
  exact congrArg (Algebra.norm (R ⧸ I)) hg

/-- In particular, the determinant norm sends 1 modulo the extended ideal to 1 modulo I. -/
theorem norm_sub_one_mem (I : Ideal R) (b : B) (h : b - 1 ∈ I.map (algebraMap R B)) :
    Algebra.norm R b - 1 ∈ I := by
  simpa only [map_one] using norm_sub_mem I b 1 h

/-- The norm of a pair is the product of the two determinant norms. -/
theorem norm_pair {C : Type*} [CommRing C] [Algebra R C]
    [Module.Free R C] [Module.Finite R C] (b : B) (c : C) :
    Algebra.norm R (b, c) = Algebra.norm R b * Algebra.norm R c := by
  exact LinearMap.det_prodMap (Algebra.lmul R B b) (Algebra.lmul R C c)

/-- The factors of a finite product may have different ranks and different scalar actions. -/
theorem norm_pi (R : Type*) [CommRing R] : ∀ {ι : Type*} [Fintype ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)] (b : ∀ i, C i),
    Algebra.norm R b = ∏ i, Algebra.norm R (b i) := by
  classical
  apply Fintype.induction_empty_option
  · intro α β _ e ih C _ _ _ _ b
    let _ : Fintype α := .ofEquiv β e.symm
    calc
      Algebra.norm R b =
          Algebra.norm R ((AlgEquiv.piCongrLeft R C e).symm b) :=
        (Algebra.norm_eq_of_algEquiv _ _).symm
      _ = ∏ i : α, Algebra.norm R (b (e i)) := ih _
      _ = ∏ i : β, Algebra.norm R (b i) := e.prod_comp (fun i ↦ Algebra.norm R (b i))
  · intro C _ _ _ _ b
    rw [Subsingleton.elim b 1, map_one, Fintype.prod_empty]
  · intro α _ ih C _ _ _ _ b
    let e : (∀ i, C i) ≃ₐ[R] C none × (∀ i : α, C (some i)) :=
      { RingEquiv.piOptionEquivProd with commutes' := fun _ ↦ rfl }
    calc
      Algebra.norm R b = Algebra.norm R (e b) := (Algebra.norm_eq_of_algEquiv _ _).symm
      _ = Algebra.norm R (b none) * Algebra.norm R (fun i : α ↦ b (some i)) := norm_pair _ _
      _ = ∏ i, Algebra.norm R (b i) := by rw [ih, Fintype.prod_option]

/-- A single component divisible by a base scalar supplies that scalar to the
power of the component rank in the norm of the whole tuple. -/
theorem pow_dvd_prod_norm_of_factor {ι : Type*} [Finite ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (q : R) (b : ∀ i, C i) (j : ι) (h : algebraMap R (C j) q ∣ b j) :
    q ^ Module.finrank R (C j) ∣ Algebra.norm R b := by
  classical
  let _ := Fintype.ofFinite ι
  rw [norm_pi R]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i ↦ Algebra.norm R (b i)) (Finset.mem_univ j))
  obtain ⟨c, hc⟩ := h
  exact ⟨Algebra.norm R c, by rw [hc, map_mul, Algebra.norm_algebraMap]⟩

/-- Over a local base a nonunit in the algebra forces the norm into the maximal ideal. -/
theorem norm_mem_maximalIdeal_iff [IsLocalRing R] (b : B) :
    Algebra.norm R b ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit b := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Algebra.norm_apply,
    ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]

/-- Componentwise divisibility by a base scalar gives divisibility of the product algebra norm. -/
theorem prod_norm_dvd_sub_one {ι : Type*} [Finite ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (q : R) (b : ∀ i, C i) (h : ∀ i, algebraMap R (C i) q ∣ b i - 1) :
    q ∣ Algebra.norm R b - 1 := by
  classical
  let _ := Fintype.ofFinite ι
  choose y hy using h
  apply Ideal.mem_span_singleton.mp
  apply norm_sub_one_mem (Ideal.span {q})
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact ⟨y, funext hy⟩

/-- Vanishing of the reduced norm of an integral tuple can be tested at any one factor. -/
theorem prod_norm_mem_maximalIdeal_iff {ι : Type*} [Finite ι] {C : ι → Type*}
    [IsLocalRing R] [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)] (b : ∀ i, C i) :
    Algebra.norm R b ∈ IsLocalRing.maximalIdeal R ↔ ∃ i, ¬ IsUnit (b i) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [norm_mem_maximalIdeal_iff, Pi.isUnit_iff, Classical.not_forall]

/-- The rational witness in a base change of a number field. -/
theorem rational_norm {H K : Type*} [Field H] [NumberField H] [CommRing K] [Algebra ℚ K]
    (x : H) : Algebra.norm K ((1 : K) ⊗ₜ[ℚ] x) = algebraMap ℚ K (Algebra.norm ℚ x) :=
  norm_baseChange ℚ K x

end AllFieldsH10.AllFieldsCore.EtaleNorm


end


/-! # §5.1–5.2 Mahler-measure height bounds -/

section


/-!
# §5.1–5.2: étale-algebra lifts and Mahler-measure height bounds on genuine number fields

Everything here is proved from Mathlib (no proof holes, no custom axioms, no structure records):

* `piMul : K ⊗[ℚ] F →ₐ[K] F`, its surjectivity, the distinguished lift `1 ⊗ x`, rationality of
  `charpoly (mult_{1 ⊗ x})`, and `charpoly_K(x) ∣ charpoly_K(mult_X)` for **every** lift `X`
  (`charpoly_dvd_charpoly_lift`, via the block-triangular charpoly of `mult_X` on `ker π`).
* Height invariance `weilHeight F (algebraMap K F b) = weilHeight K b`
  (complex embeddings for archimedean places, `Ideal.absNorm_algebraMap` for finite places).
* Coordinate-lift bound `h(∑ b_i ω_i) ≤ ∑ h(b_i) + ∑ h(ω_i) + log m`.
* Mahler/Landau root bound: archimedean places use `Polynomial.mahlerMeasure` and
  `mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`; finite places use the Gauss bound.
  Assembled as `arbitraryLift_height_bound`:
  `h(π X) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1) ≤ ∑ h(c_j) + ½ log(m+1)`.

**Scope note.** `arbitraryLift_height_bound` has coefficient `1` on `h(x)`, whereas the paper's
Lemma 5.1 has `[F:K] = 4`. The factor `[F:K]` needs all `K`-conjugates of `x` at each place
of `K`, which means extending finite places from `K` to `F` (Gauss's content lemma over Dedekind
domains). Mathlib does not have this yet, and it is not proved here.
-/

open scoped TensorProduct
open Polynomial

namespace AllFieldsH10.AllFieldsCore.MahlerLiftGenuine

section CharpolyBlock

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (W : Submodule R V)

open Module.Basis in
/-- Characteristic polynomial of an endomorphism preserving a submodule is the product of the
characteristic polynomials of the restriction and of the induced quotient map. -/
theorem charpoly_eq_charpoly_restrict_mul_mapQ (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

end CharpolyBlock

section Etale

variable (K F : Type*) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- The multiplication surjection `π : K ⊗[ℚ] F →ₐ[K] F`, `a ⊗ b ↦ a • b`. -/
noncomputable def piMul : K ⊗[ℚ] F →ₐ[K] F :=
  Algebra.TensorProduct.lift (Algebra.ofId K F) (AlgHom.id ℚ F) fun _ _ => Commute.all _ _

variable {K F}

@[simp] theorem piMul_tmul (a : K) (b : F) : piMul K F (a ⊗ₜ[ℚ] b) = algebraMap K F a * b := by
  simp [piMul]

/-- The distinguished lift `1 ⊗ x` lifts `x`. -/
theorem piMul_one_tmul (x : F) : piMul K F ((1 : K) ⊗ₜ[ℚ] x) = x := by simp

theorem piMul_surjective : Function.Surjective (piMul K F) :=
  fun x => ⟨(1 : K) ⊗ₜ[ℚ] x, piMul_one_tmul x⟩

omit [Algebra K F] in
/-- The characteristic polynomial of multiplication by the distinguished lift `1 ⊗ x` on the
étale algebra `K ⊗[ℚ] F` is the base change of the `ℚ`-characteristic polynomial of `x` on `F`;
in particular it has rational coefficients. -/
theorem charpoly_distinguishedLift (x : F) :
    (Algebra.lmul K (K ⊗[ℚ] F) ((1 : K) ⊗ₜ[ℚ] x)).charpoly =
      (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ K) :=
  EtaleNorm.charpoly_baseChange ℚ K x

omit [Algebra K F] in
theorem charpoly_distinguishedLift_coeff_rat (x : F) (j : ℕ) :
    ∃ q : ℚ, (Algebra.lmul K (K ⊗[ℚ] F) ((1 : K) ⊗ₜ[ℚ] x)).charpoly.coeff j = algebraMap ℚ K q :=
  ⟨((Algebra.lmul ℚ F x).charpoly).coeff j, by rw [charpoly_distinguishedLift, coeff_map]⟩

/-- Every lift is the distinguished lift plus an element of `ker π`. -/
theorem lift_sub_distinguished_mem_ker (X : K ⊗[ℚ] F) :
    X - (1 : K) ⊗ₜ[ℚ] (piMul K F X) ∈ RingHom.ker (piMul K F) := by
  simp [RingHom.mem_ker]

/-- **Arbitrary-lift divisibility.** For any lift `X` of `x = π X`, the characteristic
polynomial of `x` over `K` divides the characteristic polynomial of multiplication by `X` on
`K ⊗[ℚ] F`. -/
theorem charpoly_dvd_charpoly_lift (X : K ⊗[ℚ] F) :
    (Algebra.lmul K F (piMul K F X)).charpoly ∣ (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly := by
  let π : K ⊗[ℚ] F →ₗ[K] F := (piMul K F).toLinearMap
  let W : Submodule K (K ⊗[ℚ] F) := LinearMap.ker π
  let e : K ⊗[ℚ] F →ₗ[K] K ⊗[ℚ] F := Algebra.lmul K (K ⊗[ℚ] F) X
  have he : W ≤ W.comap e := by
    intro y hy
    simp only [W, Submodule.mem_comap, LinearMap.mem_ker, π, e,
      AlgHom.toLinearMap_apply] at hy ⊢
    change piMul K F (X * y) = 0
    rw [map_mul, hy, mul_zero]
  rw [charpoly_eq_charpoly_restrict_mul_mapQ W e he]
  refine Dvd.intro_left (e.restrict he).charpoly ?_
  let q : (K ⊗[ℚ] F ⧸ W) ≃ₗ[K] F := π.quotKerEquivOfSurjective (piMul_surjective)
  rw [← q.symm.charpoly_conj (Algebra.lmul K F (piMul K F X))]
  congr 2
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  apply q.injective
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  simp only [q, e, π, W]
  erw [LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  · simp
  · exact piMul_surjective

/-- The image `x = π X` is a root of the characteristic polynomial of `X` (mapped to `F`). -/
theorem aeval_piMul_charpoly_lift (X : K ⊗[ℚ] F) :
    aeval (piMul K F X) (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly = 0 := by
  obtain ⟨Q, hQ⟩ := charpoly_dvd_charpoly_lift X
  rw [hQ, map_mul]
  have h0 := LinearMap.aeval_self_charpoly (Algebra.lmul K F (piMul K F X))
  generalize (Algebra.lmul K F (piMul K F X)).charpoly = p at h0 ⊢
  rw [Polynomial.aeval_algHom_apply, ← map_zero (Algebra.lmul K F)] at h0
  rw [Algebra.lmul_injective h0, zero_mul]

end Etale

section LocalBounds

open Height AdmissibleAbsValues

/-- **Nonarchimedean (Gauss) root bound.** A root of a monic polynomial has absolute value at
most the Gauss norm `max_i |c_i|` of its coefficient vector (which contains the leading `1`). -/
theorem max_abv_root_le_of_isNonarchimedean {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) {P : F[X]} (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    max (v x) 1 ≤ ⨆ i : Fin (P.natDegree + 1), v (P.coeff i) := by
  set m := P.natDegree
  have hC1 : 1 ≤ ⨆ i : Fin (m + 1), v (P.coeff i) := by
    refine Finite.le_ciSup_of_le (Fin.last m) ?_
    simp [m, hP.coeff_natDegree]
  refine max_le ?_ hC1
  by_contra! hlt
  have hx1 : 1 < v x := hC1.trans_lt hlt
  set C := ⨆ i : Fin (m + 1), v (P.coeff i)
  have hm : m ≠ 0 := by
    intro h0
    rw [hP.natDegree_eq_zero.mp h0] at hx
    simp at hx
  have hsum := hx
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hsum
  have hxm : x ^ m = -∑ i ∈ Finset.range m, P.coeff i * x ^ i := eq_neg_of_add_eq_zero_right hsum
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm
  have hbound : v (x ^ m) ≤ C * v x ^ (m - 1) := by
    rw [hxm, AbsoluteValue.map_neg]
    refine (hv.apply_sum_le_sup hne).trans (Finset.sup'_le _ _ fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    have hci : v (P.coeff i) ≤ C :=
      Finite.le_ciSup_of_le (⟨i, by omega⟩ : Fin (m + 1)) le_rfl
    have hpow : v x ^ i ≤ v x ^ (m - 1) := pow_le_pow_right₀ hx1.le (by omega)
    exact mul_le_mul hci hpow (by positivity) (zero_le_one.trans hC1)
  rw [map_pow, show m = (m - 1) + 1 by omega, pow_succ, mul_comm] at hbound
  have hpos : 0 < v x ^ (m - 1) := by positivity
  have : v x ≤ C := le_of_mul_le_mul_right hbound hpos
  linarith

/-- Monotonicity of the Mahler measure under monic divisibility: a monic factor has Mahler
measure at most that of the polynomial it divides. -/
theorem mahlerMeasure_le_of_monic_dvd {p q : ℂ[X]} (hq : q.Monic) (hp : p.Monic) (h : q ∣ p) :
    q.mahlerMeasure ≤ p.mahlerMeasure := by
  obtain ⟨r, rfl⟩ := h
  have hr : r.Monic := hq.of_mul_monic_left hp
  rw [mahlerMeasure_mul]
  have h1 : 1 ≤ r.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hr.leadingCoeff])
  have h0 := q.mahlerMeasure_nonneg
  nlinarith

/-- **Archimedean root bound via the Mahler measure.** For a complex embedding `φ` and a root `x`
of a monic polynomial `P`, `max(|φ x|, 1)` is at most the Mahler measure of `φ(P)`. -/
theorem max_norm_root_le_mahlerMeasure {F : Type*} [Field F] (φ : F →+* ℂ) {P : F[X]}
    (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    max ‖φ x‖ 1 ≤ (P.map φ).mahlerMeasure := by
  have hQ : (P.map φ).Monic := hP.map φ
  have hmem : φ x ∈ (P.map φ).roots := by
    rw [mem_roots hQ.ne_zero, IsRoot, eval_map_apply, hx, map_zero]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  refine le_trans ?_ (prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff
    (by simp [hQ.leadingCoeff]))
  rw [ht, Multiset.map_cons, Multiset.prod_cons, max_comm]
  have : 1 ≤ (t.map fun a => max 1 ‖a‖).prod :=
    Multiset.one_le_prod_map fun _ _ => le_max_left _ _
  have h0 : 0 ≤ max 1 ‖φ x‖ := zero_le_one.trans (le_max_left _ _)
  nlinarith

/-- **Landau's inequality** (Jensen + Parseval, via Mathlib's
`mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`), stated for the coefficient vector. -/
theorem mahlerMeasure_map_le_sqrt_mul_iSup {F : Type*} [Field F] (φ : F →+* ℂ) {P : F[X]}
    (hP : P.Monic) :
    (P.map φ).mahlerMeasure ≤
      √((P.natDegree : ℝ) + 1) * ⨆ i : Fin (P.natDegree + 1), ‖φ (P.coeff i)‖ := by
  have hdeg : (P.map φ).natDegree = P.natDegree := hP.natDegree_map φ
  refine (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans ?_
  rw [hdeg]
  gcongr
  obtain ⟨i, hi⟩ := (P.map φ).exists_eq_supNorm
  rw [hi, coeff_map]
  by_cases h : i ≤ P.natDegree
  · exact Finite.le_ciSup_of_le (⟨i, by omega⟩ : Fin (P.natDegree + 1)) le_rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]
    exact Real.iSup_nonneg fun _ => norm_nonneg _

end LocalBounds

section GlobalBound

open Height AdmissibleAbsValues Function

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem hasFiniteMulSupport_iSup_nonarch {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := F) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

theorem hasFiniteMulSupport_max_nonarch (x : F) :
    (fun v : nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  fun_prop

/-- Abstract global assembly: if at every archimedean place `max(|x|_v,1) ≤ s · max_i |c_i|_v`
and at every nonarchimedean place `max(|x|_v,1) ≤ max_i |c_i|_v`, then
`H(x) ≤ s ^ totalWeight · H(c)`. -/
theorem mulHeight₁_le_of_local {ι : Type*} [Finite ι] {c : ι → F} (hc : c ≠ 0) (x : F)
    {s : ℝ} (hs : 0 ≤ s)
    (harch : ∀ v ∈ archAbsVal (K := F), max (v x) 1 ≤ s * ⨆ i, v (c i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := F), max (v x) 1 ≤ ⨆ i, v (c i)) :
    mulHeight₁ x ≤ s ^ totalWeight F * mulHeight c := by
  rw [mulHeight₁_eq, mulHeight_eq hc, ← mul_assoc]
  have hA : (archAbsVal.map fun v ↦ max (v x) 1).prod ≤
      s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
    calc (archAbsVal.map fun v ↦ max (v x) 1).prod
        ≤ (archAbsVal.map fun v ↦ s * ⨆ i, v (c i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) harch
      _ = s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hB : (∏ᶠ v : nonarchAbsVal (K := F), max (v.val x) 1) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (c i) :=
    finprod_le_finprod₀ (hasFiniteMulSupport_max_nonarch x) (fun _ ↦ by positivity)
      (hasFiniteMulSupport_iSup_nonarch hc) fun v ↦ hnon v.val v.prop
  have h0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), max (v.val x) 1 :=
    finprod_nonneg fun _ ↦ by positivity
  have h1 : 0 ≤ s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
    have := Multiset.prod_map_nonneg (s := archAbsVal (K := F))
      (f := fun v ↦ ⨆ i, v (c i)) fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _
    positivity
  exact mul_le_mul hA hB h0 h1

/-- The projective height of a tuple is at most the product of the heights of its entries
(`max(1, |c_1|_w, …) ≤ ∏_j max(1, |c_j|_w)` at every place). -/
theorem mulHeight_le_prod_mulHeight₁ {ι : Type*} [Fintype ι] (c : ι → F) :
    mulHeight c ≤ ∏ i, mulHeight₁ (c i) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mulHeight_zero]
    exact Finset.one_le_prod₀ fun i _ => one_le_mulHeight₁ _
  have : Nonempty ι := (Function.ne_iff.mp hc).nonempty
  rw [mulHeight_eq hc]
  simp only [mulHeight₁_eq]
  rw [Finset.prod_mul_distrib,
    ← finprod_prod_comm _ _ (fun i _ => hasFiniteMulSupport_max_nonarch (c i))]
  have hA : ∏ i, (archAbsVal.map fun v => max (v (c i)) 1).prod =
      (archAbsVal.map fun v => ∏ i, max (v (c i)) 1).prod := by
    rw [Finset.prod_eq_multiset_prod]
    exact Multiset.prod_map_prod_map _ _
  rw [hA]
  have hpt : ∀ v : AbsoluteValue F ℝ, ⨆ i, v (c i) ≤ ∏ i, max (v (c i)) 1 := fun v =>
    ciSup_le fun i => Finset.le_prod_max_one (Finset.mem_univ i) (fun i => v (c i))
  have hfin : (fun v : nonarchAbsVal (K := F) => ∏ i, max (v.val (c i)) 1).HasFiniteMulSupport :=
    HasFiniteMulSupport.prod (fun i => hasFiniteMulSupport_max_nonarch (c i)) _
  refine mul_le_mul
    (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ => hpt v)
    (finprod_le_finprod₀ (hasFiniteMulSupport_iSup_nonarch hc)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) hfin fun v => hpt v.val)
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (Multiset.prod_map_nonneg fun v _ => Finset.prod_nonneg fun i _ => by positivity)

theorem logHeight_le_sum_logHeight₁ {ι : Type*} [Fintype ι] (c : ι → F) :
    logHeight c ≤ ∑ i, logHeight₁ (c i) := by
  rw [logHeight_eq_log_mulHeight]
  simp only [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun i _ => (mulHeight₁_pos (c i)).ne')]
  exact Real.log_le_log (mulHeight_pos c) (mulHeight_le_prod_mulHeight₁ c)

omit [AdmissibleAbsValues F] in
theorem coeffVec_ne_zero {P : F[X]} (hP : P.Monic) :
    (fun i : Fin (P.natDegree + 1) => P.coeff i) ≠ 0 := by
  intro h
  have := congrFun h (Fin.last _)
  simp [hP.coeff_natDegree] at this

end GlobalBound

section NumberFieldBound

open Height AdmissibleAbsValues NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **Mahler/Landau height bound for a root of a monic polynomial** (genuine Mathlib heights on a
number field). For `P = X^m + c₁X^{m-1} + ⋯ + c_m ∈ F[X]` and `P(x) = 0`,
`H(x) ≤ (m+1)^{[F:ℚ]/2} · H(c_m : ⋯ : c₁ : 1)`. Archimedean places use the Mahler measure and
Landau's inequality; nonarchimedean places use the Gauss bound. -/
theorem mulHeight₁_le_of_monic_root {P : F[X]} (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    mulHeight₁ x ≤ √((P.natDegree : ℝ) + 1) ^ totalWeight F *
      mulHeight (fun i : Fin (P.natDegree + 1) => P.coeff i) := by
  refine mulHeight₁_le_of_local (coeffVec_ne_zero hP) x (Real.sqrt_nonneg _) ?_ ?_
  · intro v hv
    have hv' : IsInfinitePlace v := mem_multisetInfinitePlace.mp hv
    obtain ⟨φ, rfl⟩ := hv'
    simp only [place_apply]
    exact (max_norm_root_le_mahlerMeasure φ hP hx).trans (mahlerMeasure_map_le_sqrt_mul_iSup φ hP)
  · intro v hv
    exact max_abv_root_le_of_isNonarchimedean v (isNonarchimedean v hv) hP hx

/-- Logarithmic form: `h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1)` with the genuine absolute
logarithmic Weil height `weilHeight` and the normalised projective height of the
coefficient vector. -/
theorem weilHeight_le_of_monic_root {P : F[X]} (hP : P.Monic) {x : F}
    (hx : P.eval x = 0) :
    weilHeight F x ≤
      logHeight (fun i : Fin (P.natDegree + 1) => P.coeff i) / (Module.finrank ℚ F : ℝ) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hT : (totalWeight F : ℝ) = Module.finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := mulHeight₁_le_of_monic_root hP hx
  have hlog := Real.log_le_log (mulHeight₁_pos x) h
  rw [Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, Real.log_sqrt (by positivity),
    hT] at hlog
  rw [weilHeight, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', logHeight₁_eq_log_mulHeight₁,
    logHeight_eq_log_mulHeight]
  linarith

end NumberFieldBound

section Invariance

open NumberField NumberField.InfinitePlace Module

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [Field F] [NumberField F] [Algebra K F] in
theorem prod_pow_mult_eq_prod_embeddings (f : InfinitePlace K → ℝ) :
    ∏ w, f w ^ w.mult = ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]

/-- Every complex embedding of `K` has exactly `[F:K]` extensions to `F`. -/
theorem card_embeddings_extending (σ : K →+* ℂ) :
    Nat.card {τ : F →+* ℂ // τ.comp (algebraMap K F) = σ} = finrank K F := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  rw [← AlgHom.card K F ℂ, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun τ => { toRingHom := τ.1, commutes' := fun r => ?_ }
      invFun := fun f => ⟨f.toRingHom, ?_⟩
      left_inv := fun τ => rfl
      right_inv := fun f => rfl }
  · have := congrArg (fun g : K →+* ℂ => g r) τ.2
    simpa [RingHom.algebraMap_toAlgebra] using this
  · exact RingHom.ext fun r => f.commutes r

theorem prod_embeddings_comp_algebraMap (h : (K →+* ℂ) → ℝ) :
    ∏ τ : F →+* ℂ, h (τ.comp (algebraMap K F)) = (∏ σ : K →+* ℂ, h σ) ^ finrank K F := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : F →+* ℂ => τ.comp (algebraMap K F)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Finset.prod_congr rfl (fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]), Finset.prod_const]
  congr 1
  rw [← card_embeddings_extending (F := F) σ, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Archimedean part of the height is multiplicative under base extension. -/
theorem prod_infinitePlace_algebraMap {ι : Type*} (x : ι → K) :
    ∏ w : InfinitePlace F, (⨆ i, w (algebraMap K F (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K F := by
  rw [prod_pow_mult_eq_prod_embeddings (fun w : InfinitePlace F => ⨆ i, w (algebraMap K F (x i))),
    prod_pow_mult_eq_prod_embeddings (fun v : InfinitePlace K => ⨆ i, v (x i))]
  simp only [InfinitePlace.apply]
  exact prod_embeddings_comp_algebraMap (fun σ => ⨆ i, ‖σ (x i)‖)

theorem finrank_ringOfIntegers_eq : finrank (𝓞 K) (𝓞 F) = finrank K F :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F).symm

omit [NumberField K] [NumberField F] in
theorem coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 F) a : 𝓞 F) : F) = algebraMap K F (a : K) := rfl

/-- The finite part of the height of an integral tuple, transported to `F`. -/
theorem absNorm_span_map {ι : Type*} (y : ι → 𝓞 K) :
    (Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 F) (y i))).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ finrank K F := by
  have h : Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 F) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 F)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h, Ideal.absNorm_algebraMap, finrank_ringOfIntegers_eq]

/-- Height invariance for integral tuples: `H_F(y) = H_K(y)^[F:K]`. -/
theorem mulHeight_algebraMap_of_integral {ι : Type*} [Finite ι] (y : ι → 𝓞 K) :
    Height.mulHeight (fun i => algebraMap K F (y i)) =
      Height.mulHeight (fun i => (y i : K)) ^ finrank K F := by
  by_cases hy : y = 0
  · subst hy
    simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : ι => (0 : F)) = 0 from rfl, show (fun _ : ι => (0 : K)) = 0 from rfl,
      Height.mulHeight_zero, Height.mulHeight_zero, one_pow]
  have hx : (fun i => (y i : K)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have hx' : (fun i => algebraMap K F (y i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap K F).injective (by simpa using congrFun h i)
  let y' : ι → 𝓞 F := fun i => algebraMap (𝓞 K) (𝓞 F) (y i)
  have hy' : y' ≠ 0 := by
    intro h
    apply hx'
    funext i
    have := congrArg (fun z : 𝓞 F => (z : F)) (congrFun h i)
    simpa [y', coe_algebraMap_ringOfIntegers] using this
  have hK := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have hF := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy'
  simp only [y', coe_algebraMap_ringOfIntegers] at hF
  rw [absNorm_span_map] at hF
  rw [NumberField.mulHeight_eq hx', NumberField.mulHeight_eq hx, prod_infinitePlace_algebraMap]
  set N : ℝ := ((Ideal.span (Set.range y)).absNorm : ℝ)
  have hN : N ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hK
    exact zero_ne_one hK
  push_cast at hF
  rw [eq_inv_of_mul_eq_one_right hF, eq_inv_of_mul_eq_one_right hK, mul_pow, inv_pow]

/-- **Height invariance under extension** for arbitrary tuples:
`H_F(x) = H_K(x)^[F:K]` for `x : ι → K` viewed in `F`. -/
theorem mulHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.mulHeight (fun i => algebraMap K F (x i)) = Height.mulHeight x ^ finrank K F := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  set c : K := algebraMap (𝓞 K) K b
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.prop
  have h1 : (fun i => (y i : K)) = c • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, ← hy i]
  have h2 : (fun i => algebraMap K F (y i)) = algebraMap K F c • fun i => algebraMap K F (x i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← Pi.smul_apply c x, ← h1]
  have key := mulHeight_algebraMap_of_integral (F := F) y
  rw [h2, h1, Height.mulHeight_smul_eq_mulHeight _ hc,
    Height.mulHeight_smul_eq_mulHeight _ ((_root_.map_ne_zero _).mpr hc)] at key
  exact key

theorem logHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.logHeight (fun i => algebraMap K F (x i)) = finrank K F * Height.logHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight, mulHeight_algebraMap,
    Real.log_pow]

theorem logHeight₁_algebraMap (b : K) :
    Height.logHeight₁ (algebraMap K F b) = finrank K F * Height.logHeight₁ b := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight, ← logHeight_algebraMap]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **Invariance of the absolute logarithmic Weil height** under the extension `F/K`. -/
theorem weilHeight_algebraMap (b : K) :
    weilHeight F (algebraMap K F b) = weilHeight K b := by
  have hK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hKF : (0 : ℝ) < finrank K F := by
    have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact_mod_cast Module.finrank_pos
  rw [weilHeight, weilHeight, logHeight₁_algebraMap, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  field_simp

end Invariance

section Final

open Module

/-- Normalised absolute logarithmic projective height `h(c₀ : ⋯ : c_n) = log H_K(c) / [K:ℚ]`
(Mathlib's `Height.logHeight`, normalised like `weilHeight`). -/
noncomputable def projHeight (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (c : ι → K) : ℝ :=
  Height.logHeight c / (finrank ℚ K : ℝ)

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [Field F] [NumberField F] [Algebra K F] in
theorem projHeight_le_sum {ι : Type*} [Fintype ι] (c : ι → K) :
    projHeight K c ≤ ∑ i, weilHeight K (c i) := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [projHeight, weilHeight, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (logHeight_le_sum_logHeight₁ c) hd.le

theorem projHeight_algebraMap {ι : Type*} [Finite ι] (c : ι → K) :
    projHeight F (fun i => algebraMap K F (c i)) = projHeight K c := by
  have hK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hKF : (0 : ℝ) < finrank K F := by
    have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact_mod_cast Module.finrank_pos
  rw [projHeight, projHeight, logHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  field_simp

/-- **Coordinate-lift height bound (BB Prop. 4.1 / S2).** For any vectors `ω : Fin m → F` and
any coordinates `b : Fin m → K`,
`h(∑ b_i ω_i) ≤ ∑ h(b_i) + ∑ h(ω_i) + log m`, with the genuine Weil heights of `K` and `F`. -/
theorem weilHeight_coordinateLift_le {m : ℕ} (ω : Fin m → F) (b : Fin m → K) :
    weilHeight F (∑ i, algebraMap K F (b i) * ω i) ≤
      ∑ i, weilHeight K (b i) + ∑ i, weilHeight F (ω i) + Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hT : (Height.totalWeight F : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h1 := Height.logHeight₁_sum_le (K := F) Finset.univ fun i => algebraMap K F (b i) * ω i
  have h2 : ∑ i, Height.logHeight₁ (algebraMap K F (b i) * ω i) ≤
      ∑ i, Height.logHeight₁ (algebraMap K F (b i)) + ∑ i, Height.logHeight₁ (ω i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Height.logHeight₁_mul_le _ _
  rw [Finset.card_univ, Fintype.card_fin, hT] at h1
  rw [show ∑ i, weilHeight K (b i) = ∑ i, weilHeight F (algebraMap K F (b i)) from
    Finset.sum_congr rfl fun i _ => (weilHeight_algebraMap _).symm]
  simp only [weilHeight, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  nlinarith

/-- **Mahler-measure root bound over `K`.** If `x ∈ F` is a root of a monic `P ∈ K[X]` of degree
`m`, then `h(x) ≤ h(coefficients of P) + ½ log(m+1)` (genuine Weil heights; the coefficient
vector contains the leading `1`). -/
theorem weilHeight_le_of_aeval_eq_zero {P : K[X]} (hP : P.Monic) {x : F}
    (hx : aeval x P = 0) :
    weilHeight F x ≤
      projHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  set Q := P.map (algebraMap K F)
  have hQ : Q.Monic := hP.map _
  have hdeg : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hxQ : Q.eval x = 0 := by rw [eval_map_algebraMap, hx]
  have h := weilHeight_le_of_monic_root hQ hxQ
  have hco : Height.logHeight (fun i : Fin (Q.natDegree + 1) => Q.coeff i) =
      Height.logHeight (fun i : Fin (P.natDegree + 1) => algebraMap K F (P.coeff i)) := by
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
    funext i
    simp [Q, coeff_map]
  rw [hco, hdeg] at h
  rw [← projHeight_algebraMap (F := F)]
  exact h

/-- **Lemma 5.1 (arbitrary-lift height bound), Mathlib form.** Let `X ∈ K ⊗[ℚ] F` be any lift of
`x = π X` and `P = det(U - mult_X) ∈ K[U]`, of degree `m = [F:ℚ]`. Then
`h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1) ≤ ∑ h(c_j) + ½ log(m+1)`. -/
theorem arbitraryLift_height_bound (X : K ⊗[ℚ] F) :
    weilHeight F (piMul K F X) ≤
        projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
          (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((finrank ℚ F : ℝ) + 1) ∧
      projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
          (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1),
          weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  refine ⟨?_, projHeight_le_sum _⟩
  have h := weilHeight_le_of_aeval_eq_zero (LinearMap.charpoly_monic _)
    (aeval_piMul_charpoly_lift X)
  rwa [hdeg] at h ⊢

end Final

end AllFieldsH10.AllFieldsCore.MahlerLiftGenuine


end


/-! # Lemma 5.1: the full degree-`[F:K]` Mahler bound -/

section


/-!
# Wave 5: Full Degree-`[F:K]` (and Degree-4) Mahler-Measure Lift Bound (Lemma 5.1)

This module closes the Part 3 Mahler degree-4 coefficient gap from
`Sec5_MahlerLiftGenuine.lean`: whereas `Sec5_MahlerLiftGenuine.arbitraryLift_height_bound`
proved `h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1)` with coefficient `1` on `h(x)`,
here we prove the full degree-`[F:K]` inequality

  `[F:K] * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`

for any finite extension of number fields `F / K` and any monic polynomial `P ∈ K[X]` divisible
by `χ_{F/K}(x)` (in particular `P = det(U - mult_X)` for any arbitrary lift `X ∈ K ⊗[ℚ] F` of
`x = π(X)`), and specialize to `[F:K] = 4` (paper Lemma 5.1) and `GenuineMarkedCarrier`.

## Proof strategy (pure Mathlib, zero completions needed)

1. **Gauss's content lemma** (`gaussNorm_mul`): for any nonarchimedean absolute value `v` on
   a field `L`, the Gauss norm `‖p‖_v = sup_i v(p_i)` is multiplicative on `L[X]`. Hence if
   `∏_i (X - C (y i)) ∣ P` with `P` monic, then `∏_i max (v (y i)) 1 ≤ ‖P‖_v`.
2. **Archimedean Mahler-measure product bound** (`prod_max_norm_le_sqrt_mul_iSup_of_dvd`):
   for any complex embedding `φ : L →+* ℂ` and `∏_i (X - C (y i)) ∣ P` (`P` monic),
   multiplicativity of `Polynomial.mahlerMeasure` and Landau's inequality give
   `∏_i max ‖φ (y i)‖ 1 ≤ √(deg P + 1) * sup_j ‖φ (P_j)‖`.
3. **Global product assembly** (`sum_weilHeight_le_of_prod_linear_dvd`): multiplying
   over all archimedean and nonarchimedean places of a number field `L` yields
   `∑_i h(y_i) ≤ h(coeffs P) + ½ log(deg P + 1)`.
4. **Splitting of `χ_{F/K}(x)` over a finite splitting field `L`** (`charpoly_map_eq_prod_algHom`):
   taking `L` to be the splitting field over `K` of the minimal polynomial of a primitive
   element of `F / K`, `L` is a number field (`NumberField.of_module_finite`), Dedekind's
   linear independence of algebra homomorphisms (`linearIndependent_algHom_toLinearMap`)
   shows `L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L)`, and base change of `charpoly` gives
   `χ_{F/K}(x).map (algebraMap K L) = ∏_{τ : F →ₐ[K] L} (X - C (τ x))`.
5. **Height invariance**: applying step 3 in `L` and using `weilHeight_algebraMap`
   (each conjugate `τ x` has `h_L(τ x) = h_F(x)`) together with `projHeight_algebraMap`
   (`h_L(coeffs P) = h_K(coeffs P)`) and `Fintype.card (F →ₐ[K] L) = [F:K]` yields the exact
   factor `[F:K]` on `weilHeight F x`.
-/

open scoped TensorProduct
open Polynomial

namespace AllFieldsH10.AllFieldsCore.Wave5_MahlerDegreeFour

open AllFieldsH10.AllFieldsCore.MahlerLiftGenuine

/-! ## Section 1: Gauss's Lemma for Nonarchimedean Absolute Values -/

section GaussLemma

variable {L : Type*} [Field L]

/-- The Gauss norm of a polynomial with respect to an absolute value `v : AbsoluteValue L ℝ`. -/
noncomputable def gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) : ℝ :=
  ⨆ i : Fin (p.natDegree + 1), v (p.coeff i)

theorem gaussNorm_nonneg (v : AbsoluteValue L ℝ) (p : L[X]) : 0 ≤ gaussNorm v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

theorem abv_coeff_le_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) (i : ℕ) :
    v (p.coeff i) ≤ gaussNorm v p := by
  by_cases hi : i ≤ p.natDegree
  · exact Finite.le_ciSup_of_le ⟨i, by omega⟩ le_rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    exact gaussNorm_nonneg v p

theorem gaussNorm_le_iff (v : AbsoluteValue L ℝ) (p : L[X]) (r : ℝ) :
    gaussNorm v p ≤ r ↔ ∀ i : ℕ, v (p.coeff i) ≤ r := by
  constructor
  · intro h i
    exact (abv_coeff_le_gaussNorm v p i).trans h
  · intro h
    exact ciSup_le fun i => h i.val

theorem gaussNorm_zero (v : AbsoluteValue L ℝ) : gaussNorm v 0 = 0 := by
  apply le_antisymm _ (gaussNorm_nonneg v 0)
  rw [gaussNorm_le_iff]
  intro i
  simp

theorem gaussNorm_one (v : AbsoluteValue L ℝ) : gaussNorm v 1 = 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro i
    rw [coeff_one]
    split_ifs <;> simp
  · have h := abv_coeff_le_gaussNorm v 1 0
    rw [coeff_one_zero, map_one] at h
    exact h

theorem one_le_gaussNorm_of_monic (v : AbsoluteValue L ℝ) {p : L[X]} (hp : p.Monic) :
    1 ≤ gaussNorm v p := by
  simpa [hp.coeff_natDegree] using abv_coeff_le_gaussNorm v p p.natDegree

theorem gaussNorm_pos_of_ne_zero (v : AbsoluteValue L ℝ) {p : L[X]} (hp : p ≠ 0) :
    0 < gaussNorm v p := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hpos : 0 < v p.leadingCoeff := v.pos hlc
  exact hpos.trans_le (abv_coeff_le_gaussNorm v p p.natDegree)

theorem exists_coeff_eq_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) :
    ∃ i : ℕ, v (p.coeff i) = gaussNorm v p := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin (p.natDegree + 1) => v (p.coeff j))
  refine ⟨i.val, le_antisymm (abv_coeff_le_gaussNorm v p i.val) ?_⟩
  exact ciSup_le fun j => hi j

theorem exists_least_coeff_eq_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) :
    ∃ i₀ : ℕ, v (p.coeff i₀) = gaussNorm v p ∧ ∀ i < i₀, v (p.coeff i) < gaussNorm v p := by
  classical
  have hex := exists_coeff_eq_gaussNorm v p
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  exact lt_of_le_of_ne (abv_coeff_le_gaussNorm v p i) (Nat.find_min hex hi)

theorem abv_add_eq_left_of_lt {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {a b : L} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hv a b).trans (max_le le_rfl h.le)
  · have h1 : v a = v ((a + b) + (-b)) := by simp
    have h2 : v ((a + b) + (-b)) ≤ max (v (a + b)) (v (-b)) := hv (a + b) (-b)
    rw [AbsoluteValue.map_neg] at h2
    rw [h1]
    rcases le_total (v (a + b)) (v b) with hle | hle
    · exfalso
      have := h2.trans (max_le hle le_rfl)
      linarith
    · exact h2.trans (max_le le_rfl hle)

theorem abv_sum_lt_of_forall_lt {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L) {M : ℝ} (hM : 0 < M)
    (hf : ∀ x ∈ s, v (f x) < M) : v (∑ x ∈ s, f x) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : v (f a) < M := hf a (Finset.mem_insert_self a s)
    have hs' : v (∑ x ∈ s, f x) < M := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact (hv (f a) (∑ x ∈ s, f x)).trans_lt (max_lt ha' hs')

theorem abv_sum_le_of_forall_le {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, v (f x) ≤ M) : v (∑ x ∈ s, f x) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : v (f a) ≤ M := hf a (Finset.mem_insert_self a s)
    have hs' : v (∑ x ∈ s, f x) ≤ M := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact (hv (f a) (∑ x ∈ s, f x)).trans (max_le ha' hs')

/-- **Gauss's content lemma** for any nonarchimedean absolute value `v` on a field `L`:
the Gauss norm is multiplicative on `L[X]`. -/
theorem gaussNorm_mul {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) (p q : L[X]) :
    gaussNorm v (p * q) = gaussNorm v p * gaussNorm v q := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gaussNorm_zero]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [gaussNorm_zero]
  have hp0 : 0 < gaussNorm v p := gaussNorm_pos_of_ne_zero v hp
  have hq0 : 0 < gaussNorm v q := gaussNorm_pos_of_ne_zero v hq
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro k
    rw [coeff_mul]
    refine abv_sum_le_of_forall_le hv _ _ (by positivity) fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul (abv_coeff_le_gaussNorm v p x.1) (abv_coeff_le_gaussNorm v q x.2)
      (v.nonneg _) hp0.le
  · obtain ⟨i₀, hi₀_eq, hi₀_min⟩ := exists_least_coeff_eq_gaussNorm v p
    obtain ⟨j₀, hj₀_eq, hj₀_min⟩ := exists_least_coeff_eq_gaussNorm v q
    have hmem : (i₀, j₀) ∈ Finset.HasAntidiagonal.antidiagonal (i₀ + j₀) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have hcoeff : (p * q).coeff (i₀ + j₀) =
        p.coeff i₀ * q.coeff j₀ +
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀), p.coeff x.1 * q.coeff x.2 := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : v (p.coeff i₀ * q.coeff j₀) = gaussNorm v p * gaussNorm v q := by
      rw [map_mul, hi₀_eq, hj₀_eq]
    have hrest : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        p.coeff x.1 * q.coeff x.2) < v (p.coeff i₀ * q.coeff j₀) := by
      rw [hmain]
      refine abv_sum_lt_of_forall_lt hv _ _ (by positivity) fun x hx => ?_
      have hne : x ≠ (i₀, j₀) := Finset.ne_of_mem_erase hx
      have hsum : x.1 + x.2 = i₀ + j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hlt : x.1 < i₀ ∨ x.2 < j₀ := by
        by_contra! hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [map_mul]
      rcases hlt with hx1 | hx2
      · have h1 := hi₀_min x.1 hx1
        have h2 := abv_coeff_le_gaussNorm v q x.2
        have h3 := v.nonneg (p.coeff x.1)
        have h4 := v.nonneg (q.coeff x.2)
        nlinarith
      · have h1 := abv_coeff_le_gaussNorm v p x.1
        have h2 := hj₀_min x.2 hx2
        have h3 := v.nonneg (p.coeff x.1)
        have h4 := v.nonneg (q.coeff x.2)
        nlinarith
    have heq : v ((p * q).coeff (i₀ + j₀)) = gaussNorm v p * gaussNorm v q := by
      rw [hcoeff, abv_add_eq_left_of_lt hv hrest, hmain]
    exact heq ▸ abv_coeff_le_gaussNorm v (p * q) (i₀ + j₀)

theorem gaussNorm_prod {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L[X]) :
    gaussNorm v (∏ i ∈ s, f i) = ∏ i ∈ s, gaussNorm v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNorm_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, gaussNorm_mul hv, ih]

theorem gaussNorm_X_sub_C (v : AbsoluteValue L ℝ) (a : L) :
    gaussNorm v (X - C a) = max (v a) 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [coeff_X]
  · refine max_le ?_ ?_
    · have h0 := abv_coeff_le_gaussNorm v (X - C a) 0
      simpa [coeff_X, coeff_C] using h0
    · have h1 := abv_coeff_le_gaussNorm v (X - C a) 1
      simpa [coeff_X, coeff_C] using h1

theorem gaussNorm_le_of_monic_dvd {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {p q : L[X]} (hp : p.Monic) (hq : q.Monic) (h : q ∣ p) :
    gaussNorm v q ≤ gaussNorm v p := by
  obtain ⟨r, rfl⟩ := h
  have hr : r.Monic := hq.of_mul_monic_left hp
  rw [gaussNorm_mul hv]
  have h1 : 1 ≤ gaussNorm v r := one_le_gaussNorm_of_monic v hr
  have h0 : 0 ≤ gaussNorm v q := gaussNorm_nonneg v q
  nlinarith

/-- **Nonarchimedean product bound.** If `∏ i, (X - C (y i))` divides a monic polynomial `P`,
then `∏ i, max (v (y i)) 1 ≤ ⨆ j, v (P.coeff j)`. -/
theorem prod_max_abv_le_gaussNorm_of_dvd {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} [Fintype ι] {y : ι → L} {P : L[X]} (hP : P.Monic)
    (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, max (v (y i)) 1 ≤ ⨆ j : Fin (P.natDegree + 1), v (P.coeff j) := by
  have hQ : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  calc ∏ i, max (v (y i)) 1
      = ∏ i, gaussNorm v (X - C (y i)) :=
        Finset.prod_congr rfl fun i _ => (gaussNorm_X_sub_C v (y i)).symm
    _ = gaussNorm v (∏ i, (X - C (y i))) := (gaussNorm_prod hv _ _).symm
    _ ≤ gaussNorm v P := gaussNorm_le_of_monic_dvd hv hP hQ hdvd

end GaussLemma

/-! ## Section 2: Archimedean Product Bound via Mahler Measure -/

section ArchimedeanProduct

variable {L : Type*} [Field L]

theorem mahlerMeasure_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, ih]

/-- **Archimedean product bound.** If `∏ i, (X - C (y i))` divides a monic polynomial `P ∈ L[X]`,
then for every complex embedding `φ : L →+* ℂ`,
`∏ i, max ‖φ (y i)‖ 1 ≤ √(deg P + 1) * sup_j ‖φ (P.coeff j)‖`. -/
theorem prod_max_norm_le_sqrt_mul_iSup_of_dvd (φ : L →+* ℂ)
    {ι : Type*} [Fintype ι] {y : ι → L} {P : L[X]} (hP : P.Monic)
    (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, max ‖φ (y i)‖ 1 ≤
      √((P.natDegree : ℝ) + 1) * ⨆ j : Fin (P.natDegree + 1), ‖φ (P.coeff j)‖ := by
  set Q : L[X] := ∏ i, (X - C (y i))
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hmapQ : Q.map φ = ∏ i, (X - C (φ (y i))) := by
    simp [Q, Polynomial.map_prod]
  have h1 : ∏ i, max ‖φ (y i)‖ 1 ≤ (Q.map φ).mahlerMeasure := by
    rw [hmapQ, mahlerMeasure_prod_complex]
    gcongr with i _
    have hroot : (X - C (φ (y i))).eval (φ (y i)) = 0 := by simp
    have hle := max_norm_root_le_mahlerMeasure (RingHom.id ℂ) (monic_X_sub_C (φ (y i))) hroot
    simpa using hle
  have h2 : (Q.map φ).mahlerMeasure ≤ (P.map φ).mahlerMeasure :=
    mahlerMeasure_le_of_monic_dvd (hQ.map φ) (hP.map φ) (Polynomial.map_dvd φ hdvd)
  exact h1.trans (h2.trans (mahlerMeasure_map_le_sqrt_mul_iSup φ hP))

end ArchimedeanProduct

/-! ## Section 3: Global Product Assembly on a Number Field -/

section GlobalProduct

open Height AdmissibleAbsValues NumberField

variable {L : Type*} [Field L] [NumberField L]

/-- Abstract global product assembly over all places of `L`:
if `∏ i, max (v (y i)) 1 ≤ s * ⨆ j, v (c j)` at every archimedean place and
`∏ i, max (v (y i)) 1 ≤ ⨆ j, v (c j)` at every nonarchimedean place, then
`∏ i, H_L(y i) ≤ s ^ [L:ℚ] * H_L(c)`. -/
theorem prod_mulHeight₁_le_of_local {ι κ : Type*} [Fintype ι] [Finite κ]
    {c : κ → L} (hc : c ≠ 0) (y : ι → L) {s : ℝ} (hs : 0 ≤ s)
    (harch : ∀ v ∈ archAbsVal (K := L), ∏ i, max (v (y i)) 1 ≤ s * ⨆ j, v (c j))
    (hnon : ∀ v ∈ nonarchAbsVal (K := L), ∏ i, max (v (y i)) 1 ≤ ⨆ j, v (c j)) :
    ∏ i, mulHeight₁ (y i) ≤ s ^ totalWeight L * mulHeight c := by
  simp only [Height.mulHeight₁_eq]
  rw [Finset.prod_mul_distrib,
    ← finprod_prod_comm _ _ (fun i _ => hasFiniteMulSupport_max_nonarch (y i)),
    Height.mulHeight_eq hc, ← mul_assoc]
  have hArchEq : ∏ i, (archAbsVal.map fun v => max (v (y i)) 1).prod =
      (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod := by
    rw [Finset.prod_eq_multiset_prod]
    exact Multiset.prod_map_prod_map _ _
  rw [hArchEq]
  have hA : (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod ≤
      s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
    calc (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod
        ≤ (archAbsVal.map fun v => s * ⨆ j, v (c j)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) harch
      _ = s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hfin : (fun v : nonarchAbsVal (K := L) => ∏ i, max (v.val (y i)) 1).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun i => hasFiniteMulSupport_max_nonarch (y i)) _
  have hB : (∏ᶠ v : nonarchAbsVal (K := L), ∏ i, max (v.val (y i)) 1) ≤
      ∏ᶠ v : nonarchAbsVal (K := L), ⨆ j, v.val (c j) :=
    finprod_le_finprod₀ hfin (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      (hasFiniteMulSupport_iSup_nonarch hc) fun v => hnon v.val v.prop
  have h0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := L), ∏ i, max (v.val (y i)) 1 :=
    finprod_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have h1 : 0 ≤ s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
    have := Multiset.prod_map_nonneg (s := archAbsVal (K := L))
      (f := fun v => ⨆ j, v (c j)) fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _
    positivity
  exact mul_le_mul hA hB h0 h1

/-- Multiplicative Mahler product bound on a number field `L`: if `∏ i, (X - C (y i)) ∣ P`
with `P ∈ L[X]` monic, then `∏ i, H_L(y i) ≤ √(deg P + 1) ^ [L:ℚ] * H_L(coeffs P)`. -/
theorem prod_mulHeight₁_le_of_prod_linear_dvd {ι : Type*} [Fintype ι] {y : ι → L}
    {P : L[X]} (hP : P.Monic) (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, mulHeight₁ (y i) ≤
      √((P.natDegree : ℝ) + 1) ^ totalWeight L *
        mulHeight (fun j : Fin (P.natDegree + 1) => P.coeff j) := by
  refine prod_mulHeight₁_le_of_local (coeffVec_ne_zero hP) y (Real.sqrt_nonneg _) ?_ ?_
  · intro v hv
    have hv' : IsInfinitePlace v := mem_multisetInfinitePlace.mp hv
    obtain ⟨φ, rfl⟩ := hv'
    simp only [place_apply]
    exact prod_max_norm_le_sqrt_mul_iSup_of_dvd φ hP hdvd
  · intro v hv
    exact prod_max_abv_le_gaussNorm_of_dvd (isNonarchimedean v hv) hP hdvd

/-- Logarithmic Mahler product bound on a number field `L`: if `∏ i, (X - C (y i)) ∣ P`
with `P ∈ L[X]` monic, then
`∑ i, weilHeight L (y i) ≤ projHeight L (coeffs P) + ½ log(deg P + 1)`. -/
theorem sum_weilHeight_le_of_prod_linear_dvd {ι : Type*} [Fintype ι] {y : ι → L}
    {P : L[X]} (hP : P.Monic) (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∑ i, weilHeight L (y i) ≤
      projHeight L (fun j : Fin (P.natDegree + 1) => P.coeff j) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hT : (totalWeight L : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast totalWeight_eq_finrank L
  have h := prod_mulHeight₁_le_of_prod_linear_dvd hP hdvd
  have hpos : 0 < ∏ i, mulHeight₁ (y i) := Finset.prod_pos fun i _ => mulHeight₁_pos (y i)
  have hlog := Real.log_le_log hpos h
  rw [Real.log_prod (fun i _ => (mulHeight₁_pos (y i)).ne'),
    Real.log_mul (by positivity) (mulHeight_ne_zero _),
    Real.log_pow, Real.log_sqrt (by positivity), hT] at hlog
  simp only [weilHeight, projHeight, ← Finset.sum_div,
    logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end GlobalProduct

/-! ## Section 4: Splitting of `charpoly_K(x)` over a Splitting Field `L` -/

section CharpolySplitting

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [FiniteDimensional K F]

/-- The canonical `L`-algebra map `L ⊗[K] F →ₐ[L] ((F →ₐ[K] L) → L)` sending `l ⊗ y` to
`τ ↦ l * τ y`. -/
noncomputable def baseChangeHomPiAlgHom : L ⊗[K] F →ₐ[L] ((F →ₐ[K] L) → L) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId L ((F →ₐ[K] L) → L))
    { toFun := fun y τ => τ y
      map_one' := funext fun τ => map_one τ
      map_mul' := fun a b => funext fun τ => map_mul τ a b
      map_zero' := funext fun τ => map_zero τ
      map_add' := fun a b => funext fun τ => map_add τ a b
      commutes' := fun r => funext fun τ => τ.commutes r }
    (fun _ _ => Commute.all _ _)

omit [FiniteDimensional K F] in
@[simp]
theorem baseChangeHomPiAlgHom_tmul (l : L) (y : F) (τ : F →ₐ[K] L) :
    baseChangeHomPiAlgHom (K := K) (F := F) (L := L) (l ⊗ₜ[K] y) τ = l * τ y := by
  simp [baseChangeHomPiAlgHom]

/-- When `L` admits `[F:K]` distinct `K`-algebra homomorphisms from `F`, the base-change algebra
`L ⊗[K] F` splits as the product `L`-algebra `(F →ₐ[K] L) → L`. -/
noncomputable def baseChangeEquivPiAlgHom [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) :
    L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L) := by
  classical
  let Φ := baseChangeHomPiAlgHom (K := K) (F := F) (L := L)
  have hΦ_tmul : ∀ (l : L) (y : F) (τ : F →ₐ[K] L), Φ (l ⊗ₜ[K] y) τ = l * τ y :=
    baseChangeHomPiAlgHom_tmul
  -- Prove surjectivity via Dedekind's linear independence of algebra homomorphisms.
  have hsurj : Function.Surjective Φ := by
    let b := Module.Free.chooseBasis K F
    let ι := Module.Free.ChooseBasisIndex K F
    have hcard_eq : Fintype.card (F →ₐ[K] L) = Fintype.card ι := by
      rw [hcard, ← Module.finrank_eq_card_basis b]
    let e : (F →ₐ[K] L) ≃ ι := Fintype.equivOfCardEq hcard_eq
    let A : Matrix (F →ₐ[K] L) (F →ₐ[K] L) L := Matrix.of fun τ σ => τ (b (e σ))
    have hinjT : Function.Injective A.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hlin : ∑ τ : F →ₐ[K] L, c τ • τ.toLinearMap = (0 : F →ₗ[K] L) := by
        apply b.ext
        intro i
        have hσ := congrFun hc (e.symm i)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          A, Matrix.of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hσ
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          smul_eq_mul, LinearMap.zero_apply]
        simpa [mul_comm] using hσ
      have hli := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K F L)
      funext τ
      exact hli c hlin τ
    have hdetT : IsUnit A.transpose.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have : v = 0 := hinjT (by rw [Matrix.mulVecLin_apply, map_zero]; exact hv)
      exact hv0 this
    have hdetA : IsUnit A.det := by
      rw [← Matrix.det_transpose]
      exact hdetT
    intro v
    let w : (F →ₐ[K] L) → L := A⁻¹.mulVec v
    refine ⟨∑ σ : F →ₐ[K] L, w σ ⊗ₜ[K] b (e σ), ?_⟩
    funext τ
    rw [map_sum, Finset.sum_apply]
    have hmul : A.mulVec w = v := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA]
    calc ∑ σ : F →ₐ[K] L, Φ (w σ ⊗ₜ[K] b (e σ)) τ
        = ∑ σ : F →ₐ[K] L, A τ σ * w σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hΦ_tmul, mul_comm]
          rfl
      _ = (A.mulVec w) τ := rfl
      _ = v τ := congrFun hmul τ
  have hfin : Module.finrank L (L ⊗[K] F) = Module.finrank L ((F →ₐ[K] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, hcard]
  have hbij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  exact AlgEquiv.ofBijective Φ hbij

/-- Under the base-change equivalence, `1 ⊗ x` maps to the tuple of conjugates `(τ x)_τ`. -/
theorem baseChangeEquivPiAlgHom_one_tmul [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) (x : F) (τ : F →ₐ[K] L) :
    baseChangeEquivPiAlgHom hcard ((1 : L) ⊗ₜ[K] x) τ = τ x := by
  change baseChangeHomPiAlgHom (K := K) (F := F) (L := L) ((1 : L) ⊗ₜ[K] x) τ = τ x
  simp

/-- Over a field `L` admitting `[F:K]` distinct `K`-embeddings of `F`, the characteristic
polynomial of `x ∈ F` over `K` splits over `L` as `∏_{τ : F →ₐ[K] L} (X - C (τ x))`. -/
theorem charpoly_map_eq_prod_algHom [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) (x : F) :
    (Algebra.lmul K F x).charpoly.map (algebraMap K L) =
      ∏ τ : F →ₐ[K] L, (X - C (τ x)) := by
  classical
  let e : L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L) := baseChangeEquivPiAlgHom hcard
  have h1 : (Algebra.lmul K F x).charpoly.map (algebraMap K L) =
      (Algebra.lmul L (L ⊗[K] F) ((1 : L) ⊗ₜ[K] x)).charpoly :=
    (EtaleNorm.charpoly_baseChange K L x).symm
  have h2 : (Algebra.lmul L (L ⊗[K] F) ((1 : L) ⊗ₜ[K] x)).charpoly =
      (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)).charpoly := by
    rw [← e.toLinearEquiv.charpoly_conj]
    congr 1
    refine LinearMap.ext fun v => funext fun τ => ?_
    change e (((1 : L) ⊗ₜ[K] x) * e.symm v) τ = τ x * v τ
    rw [map_mul, e.apply_symm_apply]
    exact congrArg (· * v τ) (baseChangeEquivPiAlgHom_one_tmul hcard x τ)
  have h3 : (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)).charpoly =
      ∏ τ : F →ₐ[K] L, (X - C (τ x)) := by
    let b := Pi.basisFun L (F →ₐ[K] L)
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hmat : LinearMap.toMatrix b b (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)) =
        Matrix.diagonal (fun τ => τ x) := by
      ext τ σ
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr,
        Matrix.diagonal_apply]
      change τ x * (Pi.single (M := fun _ : F →ₐ[K] L => L) σ (1 : L)) τ =
        if τ = σ then τ x else 0
      by_cases h : τ = σ
      · subst h; simp
      · simp [h]
    rw [hmat, Matrix.charpoly_diagonal]
  rw [h1, h2, h3]

end CharpolySplitting

/-! ## Section 5: Main Degree-`[F:K]` and Degree-4 Mahler Lift Inequalities -/

section MahlerDegreeBounds

open Module

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [NumberField K] in
/-- Every `K`-algebra embedding `τ : F →ₐ[K] L` between number fields preserves the absolute
logarithmic Weil height. -/
theorem weilHeight_algHom {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (τ : F →ₐ[K] L) (x : F) :
    weilHeight L (τ x) = weilHeight F x := by
  let : Algebra F L := τ.toRingHom.toAlgebra
  exact weilHeight_algebraMap (K := F) (F := L) x

/-- **Full degree-`[F:K]` Mahler-measure bound for any monic multiple of `χ_{F/K}(x)`.**
If `P ∈ K[X]` is monic and `(Algebra.lmul K F x).charpoly ∣ P`, then
`[F:K] * h(x) ≤ h(coeffs of P) + ½ log(deg P + 1)`. -/
theorem finrank_mul_weilHeight_le_of_charpoly_dvd {P : K[X]} (hP : P.Monic) {x : F}
    (hdvd : (Algebra.lmul K F x).charpoly ∣ P) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
      projHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  classical
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let pb : PowerBasis K F := Field.powerBasisOfFiniteOfSeparable K F
  let L := (minpoly K pb.gen).SplittingField
  have : FiniteDimensional K L :=
    Polynomial.IsSplittingField.finiteDimensional L (minpoly K pb.gen)
  have : NumberField L := NumberField.of_module_finite K L
  let : Fintype (F →ₐ[K] L) := PowerBasis.AlgHom.fintype pb
  have hsplits : ((minpoly K pb.gen).map (algebraMap K L)).Splits :=
    Polynomial.SplittingField.splits (minpoly K pb.gen)
  have hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F := by
    rw [Fintype.card_eq_nat_card,
      AlgHom.natCard_of_powerBasis pb (Algebra.IsSeparable.isSeparable K pb.gen) hsplits,
      pb.finrank]
  set PL : L[X] := P.map (algebraMap K L)
  have hPL : PL.Monic := hP.map (algebraMap K L)
  have hdeg : PL.natDegree = P.natDegree := hP.natDegree_map (algebraMap K L)
  have hdvdL : (∏ τ : F →ₐ[K] L, (X - C (τ x))) ∣ PL := by
    rw [← charpoly_map_eq_prod_algHom hcard x]
    exact Polynomial.map_dvd (algebraMap K L) hdvd
  have hL := sum_weilHeight_le_of_prod_linear_dvd hPL hdvdL
  have hlhs : ∑ τ : F →ₐ[K] L, weilHeight L (τ x) =
      (Module.finrank K F : ℝ) * weilHeight F x := by
    calc ∑ τ : F →ₐ[K] L, weilHeight L (τ x)
        = ∑ _τ : F →ₐ[K] L, weilHeight F x :=
          Finset.sum_congr rfl fun τ _ => weilHeight_algHom τ x
      _ = (Fintype.card (F →ₐ[K] L) : ℝ) * weilHeight F x := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Module.finrank K F : ℝ) * weilHeight F x := by rw [hcard]
  have hco : Height.logHeight (fun j : Fin (PL.natDegree + 1) => PL.coeff j) =
      Height.logHeight (fun i : Fin (P.natDegree + 1) => algebraMap K L (P.coeff i)) := by
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
    funext i
    simp [PL, coeff_map]
  have hrhs : projHeight L (fun j : Fin (PL.natDegree + 1) => PL.coeff j) =
      projHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) := by
    rw [← projHeight_algebraMap (K := K) (F := L)]
    simp only [projHeight, hco]
  rw [hlhs, hrhs, hdeg] at hL
  exact hL

/-- Helper: the leading coefficient `1` of a monic polynomial contributes `0` to the sum of
Weil heights of all coefficients. -/
theorem weilHeight_one (K : Type*) [Field K] [NumberField K] :
    weilHeight K (1 : K) = 0 := by
  simp [weilHeight]

/-- Sum of Weil heights over all `m + 1` coefficients of a monic polynomial equals the sum over
the `m` nonleading coefficients. -/
theorem sum_weilHeight_coeffs_eq_nonleading {P : K[X]} (hP : P.Monic) :
    ∑ i : Fin (P.natDegree + 1), weilHeight K (P.coeff i) =
      ∑ i : Fin P.natDegree, weilHeight K (P.coeff i) := by
  rw [Fin.sum_univ_castSucc]
  simp [hP.coeff_natDegree, weilHeight_one]

/-- **Full degree-`[F:K]` Mahler bound directly for the characteristic polynomial `χ_{F/K}(x)`**,
both in projective-height form and in sum-of-coefficient-heights form. -/
theorem finrank_mul_weilHeight_le_charpoly (x : F) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
        projHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
            (Algebra.lmul K F x).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) ∧
      projHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
            (Algebra.lmul K F x).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K F x).charpoly.natDegree,
          weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) := by
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hdeg : (Algebra.lmul K F x).charpoly.natDegree = Module.finrank K F :=
    LinearMap.charpoly_natDegree _
  have hmonic : (Algebra.lmul K F x).charpoly.Monic := LinearMap.charpoly_monic _
  refine ⟨?_, ?_⟩
  · have h := finrank_mul_weilHeight_le_of_charpoly_dvd hmonic dvd_rfl
    exact h.trans_eq (by rw [hdeg])
  · rw [← sum_weilHeight_coeffs_eq_nonleading hmonic]
    exact projHeight_le_sum _

/-- **Full general-degree Lemma 5.1 (arbitrary-lift height bound).**
For any finite extension of number fields `F / K` and any arbitrary lift `X ∈ K ⊗[ℚ] F` of
`x = π X`, letting `P = det(U - mult_X) ∈ K[U]` of degree `m = [F:ℚ]`:
`[F:K] * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`. -/
theorem arbitraryLift_height_bound_full (X : K ⊗[ℚ] F) :
    (Module.finrank K F : ℝ) * weilHeight F (piMul K F X) ≤
        projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) ∧
      projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
          weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = Module.finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hmonic : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.Monic := LinearMap.charpoly_monic _
  refine ⟨?_, ?_⟩
  · have h := finrank_mul_weilHeight_le_of_charpoly_dvd hmonic (charpoly_dvd_charpoly_lift X)
    exact h.trans_eq (by rw [hdeg])
  · rw [← sum_weilHeight_coeffs_eq_nonleading hmonic]
    exact projHeight_le_sum _

/-- Sum-of-heights form of the general-degree arbitrary-lift bound:
`[F:K] * h(π X) ≤ ∑_{j=0}^{m-1} h(c_j) + ½ log(m + 1)`. -/
theorem arbitraryLift_height_bound_full_sum (X : K ⊗[ℚ] F) :
    (Module.finrank K F : ℝ) * weilHeight F (piMul K F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := arbitraryLift_height_bound_full X
  linarith

/-- **Paper Lemma 5.1 (degree-4 specialization).**
When `[F:K] = 4`, for any arbitrary lift `X ∈ K ⊗[ℚ] F` of `x = π X` with
`P = det(U - mult_X) = U^m + c₁ U^{m-1} + ⋯ + c_m ∈ K[U]` (`m = [F:ℚ]`):
`4 * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`. -/
theorem lemma_5_1_degree_four (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F) :
    (4 : ℝ) * weilHeight F (piMul K F X) ≤
        projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) ∧
      projHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
          weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have h := arbitraryLift_height_bound_full X
  rw [hdeg4] at h
  simpa using h

/-- **Paper Lemma 5.1 (degree-4 specialization, combined sum form).** -/
theorem lemma_5_1_degree_four_sum (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F) :
    (4 : ℝ) * weilHeight F (piMul K F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := lemma_5_1_degree_four hdeg4 X
  linarith

/-- Coefficient vector `(c_0, c_1, …, c_n)` (including leading `c_n = 1`) of the relative
characteristic polynomial `χ_{F/K}(x)`. -/
noncomputable def charpolyCoeffs (K : Type*) {F : Type*} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (x : F) : Fin (Module.finrank K F + 1) → K :=
  fun i => (Algebra.lmul K F x).charpoly.coeff i

/-- Full degree-`[F:K]` Mahler bound stated directly with `charpolyCoeffs K x`, both in
projective-height form and in sum-of-nonleading-coefficient-heights form. -/
theorem finrank_mul_weilHeight_le_charpolyCoeffs (x : F) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
        projHeight K (charpolyCoeffs K x) +
          (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) ∧
      projHeight K (charpolyCoeffs K x) ≤
        ∑ i : Fin (Module.finrank K F),
          weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) := by
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hdeg : (Algebra.lmul K F x).charpoly.natDegree = Module.finrank K F :=
    LinearMap.charpoly_natDegree _
  have ⟨h1, h2⟩ := finrank_mul_weilHeight_le_charpoly (K := K) x
  have hproj : projHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
        (Algebra.lmul K F x).charpoly.coeff i) =
      projHeight K (charpolyCoeffs K x) := by
    simp only [projHeight]
    congr 1
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
  have hsum : ∑ i : Fin (Algebra.lmul K F x).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) =
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) :=
    Fintype.sum_equiv (finCongr hdeg) _ _ fun _ => rfl
  rw [hproj] at h1 h2
  rw [hsum] at h2
  exact ⟨h1, h2⟩

/-- Combined sum-of-heights form directly for `χ_{F/K}(x)`. -/
theorem finrank_mul_weilHeight_le_charpoly_sum (x : F) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := finrank_mul_weilHeight_le_charpolyCoeffs (K := K) x
  linarith
/-- **Exact §6.1 constant `C₁` deduction from Lemma 5.1 (degree-4).**
When `[F:K] = 4` and each of the `m = [F:ℚ]` nonleading coefficients of `det(U - mult_X)` has
Weil height at most `B`, then `h(π X) ≤ (1 / 4) * (m * B + ½ log(m + 1))`. -/
theorem height_le_quarter_of_coeff_bound (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F)
    {B : ℝ}
    (hB : ∀ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
      weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤ B) :
    weilHeight F (piMul K F X) ≤
      (1 / 4) * ((Module.finrank ℚ F : ℝ) * B +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1)) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = Module.finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hsum : ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
      (Module.finrank ℚ F : ℝ) * B := by
    calc ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
            weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i)
        ≤ ∑ _i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree, B :=
          Finset.sum_le_sum fun i _ => hB i
      _ = ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Module.finrank ℚ F : ℝ) * B := by rw [hdeg]
  have hmain := lemma_5_1_degree_four_sum hdeg4 X
  linarith

end MahlerDegreeBounds

end AllFieldsH10.AllFieldsCore.Wave5_MahlerDegreeFour

end


/-! # Polynomial equations in finite field coordinates -/

section


/-!
# Polynomial equations in finite field coordinates

Finite systems can use separate free-variable, witness, and equation indices.
Restriction of scalars turns equations over a finite field extension into
equations over the base field by taking every basis coordinate.
-/

namespace AllFieldsH10.AllFieldsCore.FieldCoordinateEquations

open MvPolynomial

section Diophantine

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Diophantine definability on a tuple with coordinates indexed by `σ`.
The bound variables and equations are finite. -/
def IsDiophantineOn (P : (σ → K) → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (σ ⊕ Fin m) K),
    ∀ x, P x ↔ ∃ y : Fin m → K, ∀ j, eval (Sum.elim x y) (sys j) = 0

namespace IsDiophantineOn

/-- A presentation may use any finite types for its witness and equation indices. -/
theorem of_system {P : (σ → K) → Prop} {ι κ : Type*} [Finite ι] [Finite κ]
    (sys : κ → MvPolynomial (σ ⊕ ι) K)
    (h : ∀ x, P x ↔ ∃ y : ι → K, ∀ j, eval (Sum.elim x y) (sys j) = 0) :
    IsDiophantineOn P := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  refine ⟨_, _, fun j => rename (Sum.map id e) (sys (f.symm j)), fun x => (h x).trans ?_⟩
  have hcomp (y : Fin (Fintype.card ι) → K) :
      Sum.elim x y ∘ Sum.map id e = Sum.elim x (y ∘ e) := by
    funext j
    cases j <;> rfl
  simp only [eval_rename, hcomp]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e.symm, fun j => ?_⟩
    simpa [Function.comp_def] using hy (f.symm j)
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ e, fun j => by simpa using hy (f j)⟩

theorem congr {P Q : (σ → K) → Prop} (h : IsDiophantineOn P) (e : ∀ x, P x ↔ Q x) :
    IsDiophantineOn Q := by
  obtain ⟨m, k, sys, hs⟩ := h
  exact ⟨m, k, sys, fun x => (e x).symm.trans (hs x)⟩

private theorem eval_bind (x : τ → K) (v : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    eval x (bind₁ v p) = eval (fun i => eval x (v i)) p :=
  eval₂Hom_bind₁ _ _ _ _

/-- Coordinatewise polynomial substitution preserves Diophantine definability. -/
theorem pullback {P : (σ → K) → Prop} (h : IsDiophantineOn P)
    (v : σ → MvPolynomial τ K) :
    IsDiophantineOn (fun x => P (fun i => eval x (v i))) := by
  obtain ⟨m, k, sys, hs⟩ := h
  let sub : σ ⊕ Fin m → MvPolynomial (τ ⊕ Fin m) K :=
    Sum.elim (fun i => rename Sum.inl (v i)) (fun j => X (Sum.inr j))
  refine ⟨m, k, fun j => bind₁ sub (sys j), fun x => (hs _).trans ?_⟩
  have hsub (y : Fin m → K) :
      (fun i => eval (Sum.elim x y) (sub i)) = Sum.elim (fun i => eval x (v i)) y := by
    funext i
    cases i <;> simp [sub, eval_rename, Function.comp_def]
  simp only [eval_bind, hsub]

/-- Reindexing or repeating free coordinates preserves Diophantine definability. -/
theorem reindex {P : (σ → K) → Prop} (h : IsDiophantineOn P) (f : σ → τ) :
    IsDiophantineOn (fun x => P (x ∘ f)) := by
  simpa [Function.comp_def] using h.pullback (fun i => X (f i) : σ → MvPolynomial τ K)

theorem equation (p : MvPolynomial σ K) :
    IsDiophantineOn (fun x => eval x p = 0) := by
  refine of_system (ι := Fin 0) (fun _ : Unit => rename Sum.inl p) (fun x => ?_)
  simp [eval_rename, Function.comp_def]

theorem inequation (p : MvPolynomial σ K) :
    IsDiophantineOn (fun x => eval x p ≠ 0) := by
  refine of_system (fun _ : Unit => rename Sum.inl p * X (Sum.inr ()) - 1) (fun x => ?_)
  simp only [map_sub, map_mul, map_one, eval_rename, Sum.elim_comp_inl, eval_X, Sum.elim_inr,
    sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun _ => (eval x p)⁻¹, fun _ => mul_inv_cancel₀ h⟩
  · rintro ⟨y, hy⟩ h
    simpa [h] using hy ()

theorem and {P Q : (σ → K) → Prop} (hP : IsDiophantineOn P) (hQ : IsDiophantineOn Q) :
    IsDiophantineOn (fun x => P x ∧ Q x) := by
  obtain ⟨m, k, p, hp⟩ := hP
  obtain ⟨n, l, q, hq⟩ := hQ
  let left : σ ⊕ Fin m → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inl
  let right : σ ⊕ Fin n → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inr
  refine of_system (Sum.elim (fun j => rename left (p j)) (fun j => rename right (q j))) ?_
  intro x
  have heval (y : Fin m ⊕ Fin n → K) :
      Sum.elim x y ∘ left = Sum.elim x (y ∘ Sum.inl) ∧
      Sum.elim x y ∘ right = Sum.elim x (y ∘ Sum.inr) := by
    constructor <;> funext i <;> cases i <;> rfl
  rw [hp, hq]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    refine ⟨Sum.elim y z, fun j => ?_⟩
    cases j with
    | inl j => simpa [eval_rename, (heval _).1] using hy j
    | inr j => simpa [eval_rename, (heval _).2] using hz j
  · rintro ⟨y, hy⟩
    exact ⟨⟨y ∘ Sum.inl, fun j => by simpa [eval_rename, (heval _).1] using hy (.inl j)⟩,
      ⟨y ∘ Sum.inr, fun j => by simpa [eval_rename, (heval _).2] using hy (.inr j)⟩⟩

/-- All pairs of equations, one from each branch, are multiplied.
A solution must satisfy at least one entire branch. -/
theorem or {P Q : (σ → K) → Prop} (hP : IsDiophantineOn P) (hQ : IsDiophantineOn Q) :
    IsDiophantineOn (fun x => P x ∨ Q x) := by
  obtain ⟨m, k, p, hp⟩ := hP
  obtain ⟨n, l, q, hq⟩ := hQ
  let left : σ ⊕ Fin m → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inl
  let right : σ ⊕ Fin n → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inr
  refine of_system (fun j : Fin k × Fin l => rename left (p j.1) * rename right (q j.2)) ?_
  intro x
  have heval (y : Fin m ⊕ Fin n → K) :
      Sum.elim x y ∘ left = Sum.elim x (y ∘ Sum.inl) ∧
      Sum.elim x y ∘ right = Sum.elim x (y ∘ Sum.inr) := by
    constructor <;> funext i <;> cases i <;> rfl
  rw [hp, hq]
  have hsys (y : Fin m ⊕ Fin n → K) (j : Fin k × Fin l) :
      eval (Sum.elim x y) (rename left (p j.1) * rename right (q j.2)) =
        eval (Sum.elim x (y ∘ Sum.inl)) (p j.1) *
          eval (Sum.elim x (y ∘ Sum.inr)) (q j.2) := by
    rw [map_mul, eval_rename, eval_rename, (heval y).1, (heval y).2]
  constructor
  · rintro (⟨y, hy⟩ | ⟨z, hz⟩)
    · refine ⟨Sum.elim y (fun _ => 0), fun j => ?_⟩
      rw [hsys]
      simpa using Or.inl (hy j.1)
    · refine ⟨Sum.elim (fun _ => 0) z, fun j => ?_⟩
      rw [hsys]
      simpa using Or.inr (hz j.2)
  · rintro ⟨y, hy⟩
    by_cases h : ∀ j, eval (Sum.elim x (y ∘ Sum.inl)) (p j) = 0
    · exact Or.inl ⟨_, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine Or.inr ⟨y ∘ Sum.inr, fun j => ?_⟩
      have hij := hy (i, j)
      rw [hsys] at hij
      exact (mul_eq_zero.mp hij).resolve_left hi

/-- Move a finite block of free coordinates into the existential witnesses. -/
theorem exists_tuple [Finite τ] {P : ((σ ⊕ τ) → K) → Prop} (h : IsDiophantineOn P) :
    IsDiophantineOn (fun x => ∃ y : τ → K, P (Sum.elim x y)) := by
  obtain ⟨m, k, sys, hs⟩ := h
  let e := Equiv.sumAssoc σ τ (Fin m)
  refine of_system (fun j => rename e (sys j)) (fun x => ?_)
  have heval (y : τ ⊕ Fin m → K) :
      Sum.elim x y ∘ e = Sum.elim (Sum.elim x (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    funext i
    rcases i with (a | b) | c <;> rfl
  simp only [hs, eval_rename, heval]
  constructor
  · rintro ⟨y, z, hyz⟩
    exact ⟨Sum.elim y z, hyz⟩
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ Sum.inl, y ∘ Sum.inr, hy⟩

end IsDiophantineOn
end Diophantine

end AllFieldsH10.AllFieldsCore.FieldCoordinateEquations


end


/-! # Restriction of scalars for Diophantine systems -/

section


/-! # Polynomial equations over a finite extension in base-field coordinates -/

namespace AllFieldsH10.AllFieldsCore.Sec6_FieldRestriction

open MvPolynomial

variable {K F σ ι : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype ι] [Fintype σ]

/-- Apply a base-field linear functional to the coefficients of a polynomial.
It commutes with evaluation at a tuple of base-field elements. -/
noncomputable def coefficientComponent (l : F →ₗ[K] K) (p : MvPolynomial σ F) :
    MvPolynomial σ K := ∑ d ∈ p.support, monomial d (l (p.coeff d))

theorem eval_coefficientComponent (l : F →ₗ[K] K) (p : MvPolynomial σ F) (x : σ → K) :
    eval x (coefficientComponent l p) = l (eval (fun j => algebraMap K F (x j)) p) := by
  classical
  rw [coefficientComponent, map_sum, eval_eq']
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial]
  have hprod : (∏ j, (algebraMap K F (x j)) ^ m j) =
      algebraMap K F (∏ j, (x j) ^ m j) := by simp [map_prod]
  rw [hprod, mul_comm (p.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simp [Finsupp.prod_pow]

noncomputable def expandVariables (b : Module.Basis ι K F) (p : MvPolynomial σ F) :
    MvPolynomial (σ × ι) F :=
  aeval (fun j : σ => ∑ i : ι, C (b i) * X (j,i)) p

noncomputable def assemble (b : Module.Basis ι K F) (x : σ × ι → K) (j : σ) : F :=
  ∑ i, x (j,i) • b i

omit [Fintype σ] in
theorem eval_expandVariables (b : Module.Basis ι K F) (p : MvPolynomial σ F) (x : σ × ι → K) :
    eval (fun i => algebraMap K F (x i)) (expandVariables b p) = eval (assemble b x) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [expandVariables]
  | add p q hp hq => simpa [expandVariables, map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [expandVariables, map_mul, aeval_X, eval_X, map_sum, eval_C] at *
    rw [hp]
    simp [assemble, Algebra.smul_def, mul_comm]

/-- One extension-field equation is equivalent to one base-field equation
per basis element, with all extension variables expanded in the same basis. -/
theorem zero_iff_coordinate_equations (b : Module.Basis ι K F) (p : MvPolynomial σ F)
    (x : σ × ι → K) :
    eval (assemble b x) p = 0 ↔
      ∀ i, eval x (coefficientComponent (b.coord i) (expandVariables b p)) = 0 := by
  simp_rw [eval_coefficientComponent, eval_expandVariables]
  constructor
  · intro h i
    rw [h, map_zero]
  · intro h
    apply b.repr.injective
    ext i
    simpa using h i

/-- Restriction of scalars commutes with existential projection. Free
coordinates remain fixed while a single base-field tuple represents each
extension-field witness for all equations at once. -/
theorem exists_system_iff {τ κ : Type*} [Fintype τ] (b : Module.Basis ι K F)
    (ps : κ → MvPolynomial (σ ⊕ τ) F) (x : σ × ι → K) :
    (∃ y : τ → F, ∀ j, eval (Sum.elim (assemble b x) y) (ps j) = 0) ↔
    ∃ z : τ × ι → K, ∀ j i, eval (fun ji : (σ ⊕ τ) × ι =>
      ji.1.elim (fun a => x (a,ji.2)) (fun a => z (a,ji.2)))
        (coefficientComponent (b.coord i) (expandVariables b (ps j))) = 0 := by
  classical
  let tuple (z : τ × ι → K) (ji : (σ ⊕ τ) × ι) : K :=
    ji.1.elim (fun a => x (a,ji.2)) (fun a => z (a,ji.2))
  have htuple (z : τ × ι → K) :
      assemble b (tuple z) = Sum.elim (assemble b x) (assemble b z) := by
    funext j
    cases j <;> rfl
  constructor
  · rintro ⟨y, hy⟩
    let z (ji : τ × ι) := b.repr (y ji.1) ji.2
    have hz : assemble b z = y := by
      funext j
      exact b.sum_repr (y j)
    refine ⟨z, fun j => (zero_iff_coordinate_equations b (ps j) (tuple z)).mp ?_⟩
    rw [htuple, hz]
    exact hy j
  · rintro ⟨z, hz⟩
    refine ⟨assemble b z, fun j => ?_⟩
    rw [← htuple]
    exact (zero_iff_coordinate_equations b (ps j) (tuple z)).mpr (hz j)

end AllFieldsH10.AllFieldsCore.Sec6_FieldRestriction


end


/-! # The Weierstrass model `y(y+B) = x³` -/

section


namespace AllFieldsH10.AllFieldsCore.Sec2_MarkedCurvePoints

open WeierstrassCurve WeierstrassCurve.Affine

/-- The Weierstrass model `y(y+B) = x³`. -/
def model {R : Type*} (B : R) [Zero R] : WeierstrassCurve R :=
  ⟨0, 0, B, 0, 0⟩

@[simp] theorem model_equation {R : Type*} [CommRing R] (B x y : R) :
    (model B).toAffine.Equation x y ↔ y * (y + B) = x ^ 3 := by
  rw [equation_iff']
  simp only [model, zero_mul, add_zero, pow_two, sub_eq_zero]
  rw [mul_add, mul_comm B y]

@[simp] theorem model_discriminant {R : Type*} [CommRing R] (B : R) :
    (model B).Δ = -27 * B ^ 4 := by
  simp [model, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem model_isElliptic {F : Type*} [Field F] [NeZero (3 : F)] {B : F} (hB : B ≠ 0) :
    (model B).IsElliptic := by
  constructor
  rw [model_discriminant, show (-27 : F) = -(3 : F) ^ 3 by norm_num]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _)))
    (pow_ne_zero _ hB))

theorem model_nonsingular {F : Type*} [Field F] [NeZero (3 : F)] {B x y : F} (hB : B ≠ 0)
    (heq : y * (y + B) = x ^ 3) : (model B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff', model_equation]
  refine ⟨heq, ?_⟩
  simp only [model, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  by_cases hx : x = 0
  · right
    subst x
    rw [zero_pow (by decide : 3 ≠ 0), mul_eq_zero] at heq
    rcases heq with rfl | hy
    · simpa
    · have hy' : y = -B := eq_neg_of_add_eq_zero_left hy
      rw [hy', show 2 * -B + B = -B by ring]
      exact neg_ne_zero.mpr hB
  · left
    exact mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hx)

end AllFieldsH10.AllFieldsCore.Sec2_MarkedCurvePoints

end


/-! # §6: the elliptic curve group law is Diophantine -/

section


set_option autoImplicit false

/-!
# §6, Lane L1: the elliptic curve group law is Diophantine

Points of `E_B : y(y + B) = x³` over `F` are coded by triples `(flag, x, y) ∈ F³`
(`flag = 0` for the point at infinity, `flag = 1` for an affine point). We prove:

* the set of codes of points, the graph of Mathlib's addition (all cases), negation,
  the CM action and multiplication by `3` (hence `Λ = [3]E_B(F)`) are Diophantine over `F`;
* restriction of scalars: every such relation is Diophantine over `K` for a finite
  extension `F/K` (with coordinates in a `K`-basis of `F`);
* interpretation: from a `ConcreteCMRankOneAllK` basis and a Diophantine squaring relation on
  `Λ`, the graph of `EisensteinInt` multiplication on `Λ` (by polarization), the subgroup
  `ℤ · P₀` (by the positive-existential Pell formula) and hence `(ℤ, +, ·)` are
  Diophantine over `K`.
-/

namespace AllFieldsH10.AllFieldsCore.Sec6_EllipticDiophantine

open MvPolynomial
open AllFieldsH10.AllFieldsCore.FieldCoordinateEquations

/-! ## Polynomial functions and a small Diophantine toolkit -/

section Toolkit

variable {F : Type*} [Field F] {σ : Type*}

/-- A function of a coordinate tuple that is given by a polynomial. -/
def IsPolyFn (f : (σ → F) → F) : Prop :=
  ∃ p : MvPolynomial σ F, ∀ x, eval x p = f x

namespace IsPolyFn

theorem const (c : F) : IsPolyFn (σ := σ) (fun _ => c) := ⟨C c, fun _ => eval_C _⟩

theorem var (i : σ) : IsPolyFn (fun x : σ → F => x i) := ⟨X i, fun _ => eval_X _⟩

theorem add {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem sub {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by simp [hp, hq]⟩

theorem mul {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem neg {f : (σ → F) → F} (hf : IsPolyFn f) : IsPolyFn (fun x => -f x) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun x => by simp [hp]⟩

theorem pow {f : (σ → F) → F} (hf : IsPolyFn f) (n : ℕ) : IsPolyFn (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by simp [hp]⟩

end IsPolyFn

theorem dio_eq {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDiophantineOn (fun x => f x = g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact (IsDiophantineOn.equation (p - q)).congr fun x => by simp [hp, hq, sub_eq_zero]

theorem dio_ne {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDiophantineOn (fun x => f x ≠ g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact (IsDiophantineOn.inequation (p - q)).congr fun x => by simp [hp, hq, sub_eq_zero]

theorem dio_true : IsDiophantineOn (fun _ : σ → F => True) :=
  (IsDiophantineOn.equation (0 : MvPolynomial σ F)).congr fun x => by simp

/-- One existential field variable. -/
theorem dio_exists {P : (σ → F) → F → Prop}
    (h : IsDiophantineOn (fun z : σ ⊕ Unit → F => P (fun i => z (Sum.inl i)) (z (Sum.inr ())))) :
    IsDiophantineOn (fun x => ∃ t, P x t) := by
  refine (IsDiophantineOn.exists_tuple (τ := Unit) h).congr fun x => ?_
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y (), hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩

theorem dio_forall_fin : ∀ (n : ℕ) {P : Fin n → (σ → F) → Prop},
    (∀ i, IsDiophantineOn (P i)) → IsDiophantineOn (fun x => ∀ i, P i x)
  | 0, _, _ => dio_true.congr fun x => by simp
  | n + 1, _, h => ((h 0).and (dio_forall_fin n fun i => h i.succ)).congr fun x => by
      rw [Fin.forall_fin_succ]

theorem dio_forall {ι : Type*} [Finite ι] {P : ι → (σ → F) → Prop}
    (h : ∀ i, IsDiophantineOn (P i)) : IsDiophantineOn (fun x => ∀ i, P i x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine (dio_forall_fin n fun j => h (e.symm j)).congr fun x => ?_
  exact ⟨fun hx i => by simpa using hx (e i), fun hx j => hx _⟩

/-- Restriction of scalars for a single Diophantine predicate: a Diophantine predicate on
`F`-tuples becomes a Diophantine predicate on their `K`-coordinates in a basis. -/
theorem dio_restrict {K : Type*} [Field K] [Algebra K F] {ι : Type*} [Fintype ι] [Finite σ]
    (b : Module.Basis ι K F) {P : (σ → F) → Prop} (h : IsDiophantineOn P) :
    IsDiophantineOn (fun x : σ × ι → K => P (Sec6_FieldRestriction.assemble b x)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨m, k, sys, hs⟩ := h
  let g : (σ ⊕ Fin m) × ι → (σ × ι) ⊕ (Fin m × ι) :=
    fun p => p.1.elim (fun a => Sum.inl (a, p.2)) (fun a => Sum.inr (a, p.2))
  refine IsDiophantineOn.of_system (ι := Fin m × ι) (κ := Fin k × ι)
    (fun ji => rename g (Sec6_FieldRestriction.coefficientComponent (b.coord ji.2)
      (Sec6_FieldRestriction.expandVariables b (sys ji.1)))) fun x => ?_
  rw [hs, Sec6_FieldRestriction.exists_system_iff b sys x]
  simp only [eval_rename, Prod.forall]
  have hg (z : Fin m × ι → K) : (Sum.elim x z ∘ g) =
      fun ji : (σ ⊕ Fin m) × ι => ji.1.elim (fun a => x (a, ji.2)) (fun a => z (a, ji.2)) := by
    funext ⟨j, i⟩
    cases j <;> rfl
  simp only [hg]

end Toolkit

/-- Prove `IsPolyFn f` for an explicit polynomial expression `f`. -/
macro "polyfn" : tactic => `(tactic| repeat (first
  | exact IsPolyFn.var _
  | exact IsPolyFn.const _
  | apply IsPolyFn.sub
  | apply IsPolyFn.add
  | apply IsPolyFn.mul
  | apply IsPolyFn.neg
  | apply IsPolyFn.pow))

/-- Prove `IsDiophantineOn P` for a positive-existential combination of polynomial
equations and inequations. -/
macro "dioph" : tactic => `(tactic| repeat (first
  | exact dio_true
  | apply IsDiophantineOn.and
  | apply IsDiophantineOn.or
  | (apply dio_exists; beta_reduce)
  | (apply dio_ne <;> polyfn)
  | (apply dio_eq <;> polyfn)))


/-! ## Diophantine relations between coded objects -/

/-- An injective coding of objects of type `α` by `ρ`-tuples over `k`, whose image is
Diophantine. -/
structure Coding (k : Type*) [Field k] (α : Type*) (ρ : Type*) where
  e : α → ρ → k
  inj : Function.Injective e
  im : IsDiophantineOn (fun v : ρ → k => ∃ a, e a = v)

namespace Coding

variable {k : Type*} [Field k] {α ρ : Type*} (C : Coding k α ρ)

/-- A relation between `ι`-indexed coded objects is Diophantine if the set of codes of
its solutions is Diophantine. -/
def Dioph {ι : Type*} (R : (ι → α) → Prop) : Prop :=
  IsDiophantineOn (fun x : ι × ρ → k => ∃ a : ι → α, (∀ i r, C.e (a i) r = x (i, r)) ∧ R a)

variable {C}

theorem Dioph.congr {ι : Type*} {R S : (ι → α) → Prop} (h : C.Dioph R) (hRS : ∀ a, R a ↔ S a) :
    C.Dioph S :=
  IsDiophantineOn.congr h fun _ => exists_congr fun a => and_congr_right' (hRS a)

theorem Dioph.or {ι : Type*} {R S : (ι → α) → Prop} (hR : C.Dioph R) (hS : C.Dioph S) :
    C.Dioph (fun a => R a ∨ S a) := by
  refine (IsDiophantineOn.or hR hS).congr fun x => ?_
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, ha, Or.inl h⟩
    · exact ⟨a, ha, Or.inr h⟩
  · rintro ⟨a, ha, h | h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩

theorem eq_of_codes {ι : Type*} {a b : ι → α} {x : ι × ρ → k} (ha : ∀ i r, C.e (a i) r = x (i, r))
    (hb : ∀ i r, C.e (b i) r = x (i, r)) : a = b :=
  funext fun i => C.inj (funext fun r => (ha i r).trans (hb i r).symm)

theorem Dioph.and {ι : Type*} {R S : (ι → α) → Prop} (hR : C.Dioph R) (hS : C.Dioph S) :
    C.Dioph (fun a => R a ∧ S a) := by
  refine (IsDiophantineOn.and hR hS).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, h⟩, ⟨b, hb, h'⟩⟩
    obtain rfl := eq_of_codes ha hb
    exact ⟨a, ha, h, h'⟩
  · rintro ⟨a, ha, h, h'⟩
    exact ⟨⟨a, ha, h⟩, ⟨a, ha, h'⟩⟩

theorem Dioph.univ (ι : Type*) [Finite ι] : C.Dioph (fun _ : ι → α => True) := by
  classical
  refine (dio_forall fun i => C.im.reindex (fun r : ρ => (i, r))).congr fun x => ?_
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, fun i r => congrFun (ha i) r, trivial⟩
  · rintro ⟨a, ha, -⟩ i
    exact ⟨a i, funext fun r => ha i r⟩

/-- Diophantine conditions on the codes give Diophantine relations. -/
theorem Dioph.of_code {ι : Type*} [Finite ι] {R : (ι → α) → Prop} {P : (ι × ρ → k) → Prop}
    (hP : IsDiophantineOn P) (hR : ∀ a, R a ↔ P (fun p => C.e (a p.1) p.2)) : C.Dioph R := by
  refine (IsDiophantineOn.and (Dioph.univ (C := C) ι) hP).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, hx⟩
    refine ⟨a, ha, (hR a).mpr ?_⟩
    convert hx using 1
    funext p
    exact ha p.1 p.2
  · rintro ⟨a, ha, hRa⟩
    refine ⟨⟨a, ha, trivial⟩, ?_⟩
    convert (hR a).mp hRa using 1
    funext p
    exact (ha p.1 p.2).symm

theorem Dioph.pullback {ι κ : Type*} [Finite ι] {R : (κ → α) → Prop} (h : C.Dioph R)
    (f : κ → ι) : C.Dioph (fun a : ι → α => R (a ∘ f)) := by
  refine (IsDiophantineOn.and (Dioph.univ (C := C) ι)
    (h.reindex (fun p : κ × ρ => (f p.1, p.2)))).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, ⟨b, hb, hR⟩⟩
    refine ⟨a, ha, ?_⟩
    have : b = a ∘ f := funext fun j => C.inj (funext fun r => (hb j r).trans (ha (f j) r).symm)
    show R (a ∘ f)
    rwa [← this]
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, ⟨a ∘ f, fun j r => ha (f j) r, hR⟩⟩

theorem Dioph.exists_ {ι κ : Type*} [Finite κ] [Finite ρ] {R : (ι ⊕ κ → α) → Prop}
    (h : C.Dioph R) : C.Dioph (fun a : ι → α => ∃ b : κ → α, R (Sum.elim a b)) := by
  have h' := IsDiophantineOn.exists_tuple (τ := κ × ρ) (h.reindex (Equiv.sumProdDistrib ι κ ρ))
  refine h'.congr fun x => ?_
  constructor
  · rintro ⟨y, a, ha, hR⟩
    refine ⟨a ∘ Sum.inl, fun i r => ha (Sum.inl i) r, a ∘ Sum.inr, ?_⟩
    simpa using hR
  · rintro ⟨a, ha, b, hR⟩
    refine ⟨fun p => C.e (b p.1) p.2, Sum.elim a b, ?_, hR⟩
    rintro (i | j) r
    · exact ha i r
    · rfl

/-- One existentially quantified coded object. -/
theorem Dioph.exists_one {ι : Type*} [Finite ρ] {R : (ι → α) → α → Prop}
    (h : C.Dioph (fun a : ι ⊕ Unit → α => R (fun i => a (Sum.inl i)) (a (Sum.inr ())))) :
    C.Dioph (fun a : ι → α => ∃ t, R a t) :=
  (Dioph.exists_ (κ := Unit) h).congr fun _ =>
    ⟨fun ⟨b, hb⟩ => ⟨b (), hb⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

theorem Dioph.pull1 {ι : Type*} [Finite ι] {Rel : α → Prop}
    (h : C.Dioph (fun a : Fin 1 → α => Rel (a 0))) (i : ι) :
    C.Dioph (fun a : ι → α => Rel (a i)) :=
  (h.pullback ![i]).congr fun _ => by simp

theorem Dioph.pull2 {ι : Type*} [Finite ι] {Rel : α → α → Prop}
    (h : C.Dioph (fun a : Fin 2 → α => Rel (a 0) (a 1))) (i j : ι) :
    C.Dioph (fun a : ι → α => Rel (a i) (a j)) :=
  (h.pullback ![i, j]).congr fun _ => by simp

theorem Dioph.pull3 {ι : Type*} [Finite ι] {Rel : α → α → α → Prop}
    (h : C.Dioph (fun a : Fin 3 → α => Rel (a 0) (a 1) (a 2))) (i j l : ι) :
    C.Dioph (fun a : ι → α => Rel (a i) (a j) (a l)) :=
  (h.pullback ![i, j, l]).congr fun _ => by simp

theorem Dioph.eq {ι : Type*} [Finite ι] [Finite ρ] (i j : ι) :
    C.Dioph (fun a : ι → α => a i = a j) :=
  Dioph.of_code (dio_forall fun r => dio_eq (IsPolyFn.var (i, r)) (IsPolyFn.var (j, r)))
    fun a => ⟨fun h r => by simp only [h], fun h => C.inj (funext h)⟩

end Coding

/-! ## Points of `E_B : y (y + B) = x³` and their codes -/

section Curve

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (B : F)

/-- The CM curve `E_B : y² + B y = x³` (the model `⟨0, 0, B, 0, 0⟩`). -/
abbrev cmCurve : WeierstrassCurve F := Sec2_MarkedCurvePoints.model B

/-- The nonsingular points of `E_B` over `F`, with Mathlib's group law. -/
abbrev Pt := (cmCurve B).toAffine.Point

/-- The code `(flag, x, y) ∈ F³` of a point: `(0,0,0)` for `0`, `(1, x, y)` for `(x, y)`. -/
def enc : Pt B → Fin 3 → F
  | .zero => ![0, 0, 0]
  | .some x y _ => ![1, x, y]

@[simp] lemma enc_zero : enc B .zero = ![0, 0, 0] := rfl

@[simp] lemma enc_zero' : enc B 0 = ![0, 0, 0] := rfl

@[simp] lemma enc_some {x y : F} (h : (cmCurve B).toAffine.Nonsingular x y) :
    enc B (.some x y h) = ![1, x, y] := rfl

theorem enc_injective : Function.Injective (enc B) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simpa using congrFun hPQ 0
  · simpa using congrFun hPQ 0
  · have h1 := congrFun hPQ 1
    have h2 := congrFun hPQ 2
    simp only [enc_some, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h1 h2
    subst h1 h2
    rfl

/-- The polynomial conditions cutting out the codes of points. -/
def ValidCode (v : Fin 3 → F) : Prop :=
  (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 1 ∧ v 2 * (v 2 + B) = v 1 ^ 3)

theorem exists_enc_iff [NeZero (3 : F)] (hB : B ≠ 0) (v : Fin 3 → F) :
    (∃ P, enc B P = v) ↔ ValidCode B v := by
  constructor
  · rintro ⟨_ | ⟨x, y, h⟩, rfl⟩
    · left
      simp
    · right
      refine ⟨by simp, ?_⟩
      simpa using (Sec2_MarkedCurvePoints.model_equation B x y).mp h.1
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h⟩)
    · exact ⟨.zero, by funext i; fin_cases i <;> simp [h0, h1, h2]⟩
    · exact ⟨.some (v 1) (v 2) (Sec2_MarkedCurvePoints.model_nonsingular hB h),
        by funext i; fin_cases i <;> simp [h0]⟩

theorem validCode_dioph : IsDiophantineOn (ValidCode B) := by
  unfold ValidCode
  dioph

/-- The coding of points of `E_B(F)` by `F³`. -/
def ptCoding [NeZero (3 : F)] (hB : B ≠ 0) : Coding F (Pt B) (Fin 3) where
  e := enc B
  inj := enc_injective B
  im := (validCode_dioph B).congr fun v => (exists_enc_iff B hB v).symm

variable [NeZero (3 : F)] (hB : B ≠ 0)

/-! ### The point at infinity, constant points, negation, CM -/

theorem zero_dioph : (ptCoding B hB).Dioph (fun a : Fin 1 → Pt B => a 0 = 0) := by
  refine Coding.Dioph.of_code (P := fun x => x (0, 0) = 0) (by dioph) fun a => ?_
  show a 0 = 0 ↔ enc B (a 0) 0 = 0
  rcases a 0 with _ | ⟨x, y, h⟩
  · simp [Point.zero_def]
  · simp only [enc_some, Matrix.cons_val_zero, one_ne_zero, iff_false]
    exact Point.some_ne_zero h

theorem const_dioph (P₀ : Pt B) : (ptCoding B hB).Dioph (fun a : Fin 1 → Pt B => a 0 = P₀) :=
  Coding.Dioph.of_code (P := fun x => ∀ r, x (0, r) = enc B P₀ r)
    (dio_forall fun r => dio_eq (IsPolyFn.var _) (IsPolyFn.const _))
    fun a => ⟨fun h r => by show enc B (a 0) r = enc B P₀ r; rw [h], fun h => enc_injective B (funext h)⟩

/-- Coordinates of negation: `-(x, y) = (x, -y - B)`. -/
def NegCode (u v : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 = 1 ∧ v 0 = 1 ∧ v 1 = u 1 ∧ v 2 = -u 2 - B)

omit [NeZero (3 : F)] in
theorem neg_iff (P Q : Pt B) : Q = -P ↔ NegCode B (enc B P) (enc B Q) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · simp [NegCode, ← Point.zero_def]
  · simp [NegCode, ← Point.zero_def]
  · simp [NegCode, Point.neg_some]
  · simp [NegCode, Point.neg_some, Sec2_MarkedCurvePoints.model]

theorem neg_dioph : (ptCoding B hB).Dioph (fun a : Fin 2 → Pt B => a 1 = -a 0) :=
  Coding.Dioph.of_code
    (P := fun x => NegCode B (fun r => x (0, r)) (fun r => x (1, r))) (by unfold NegCode; dioph)
    fun a => neg_iff B (a 0) (a 1)

/-- The coordinate formula of the CM action `[ζ](x, y) = (ζ x, y)` (cf.
`MarkedCarrierAllK.CMCoordinates`). -/
def CMRel (ζ : F) : Pt B → Pt B → Prop
  | .zero, .zero => True
  | .some x y _, .some x' y' _ => x' = ζ * x ∧ y' = y
  | _, _ => False

def CMCode (ζ : F) (u v : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 = 1 ∧ v 0 = 1 ∧ v 1 = ζ * u 1 ∧ v 2 = u 2)

omit [NeZero (3 : F)] in
theorem cm_iff (ζ : F) (P Q : Pt B) : CMRel B ζ P Q ↔ CMCode ζ (enc B P) (enc B Q) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩ <;> simp [CMRel, CMCode]

theorem cm_dioph (ζ : F) : (ptCoding B hB).Dioph (fun a : Fin 2 → Pt B => CMRel B ζ (a 0) (a 1)) :=
  Coding.Dioph.of_code
    (P := fun x => CMCode ζ (fun r => x (0, r)) (fun r => x (1, r))) (by unfold CMCode; dioph)
    fun a => cm_iff B ζ (a 0) (a 1)

end Curve

/-! ### The graph of addition -/

section Addition

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (B : F)

/-- The slope of the chord/tangent, as a Diophantine condition. -/
def SlopeCode (x₁ x₂ y₁ y₂ l : F) : Prop :=
  (x₁ ≠ x₂ ∧ l * (x₁ - x₂) = y₁ - y₂) ∨
  (x₁ = x₂ ∧ ((2 * y₁ + B ≠ 0 ∧ l * (2 * y₁ + B) = 3 * x₁ ^ 2) ∨ (2 * y₁ + B = 0 ∧ l = 0)))

/-- Coordinates of `w = u + v`, covering `u = 0`, `v = 0`, `u = -v`, doubling and the chord. -/
def AddCode (u v w : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = v 2) ∨
  (v 0 = 0 ∧ w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2) ∨
  (u 0 = 1 ∧ v 0 = 1 ∧ u 1 = v 1 ∧ u 2 = -v 2 - B ∧ w 0 = 0) ∨
  (u 0 = 1 ∧ v 0 = 1 ∧ (u 1 ≠ v 1 ∨ u 2 ≠ -v 2 - B) ∧
    ∃ l, SlopeCode B (u 1) (v 1) (u 2) (v 2) l ∧
      w 0 = 1 ∧ w 1 = l ^ 2 - u 1 - v 1 ∧ w 2 = -(l * (w 1 - u 1) + u 2) - B)

variable [DecidableEq F]

theorem slopeCode_iff {x₁ x₂ y₁ y₂ l : F} (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂ - B)) :
    SlopeCode B x₁ x₂ y₁ y₂ l ↔ l = (cmCurve B).toAffine.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (cmCurve B).toAffine.negY x₁ y₂ := by
      simpa [Sec2_MarkedCurvePoints.model] using fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl hy]
    have hden : y₁ - (cmCurve B).toAffine.negY x₁ y₁ = 2 * y₁ + B := by
      simp [Sec2_MarkedCurvePoints.model]; ring
    have hnum : 3 * x₁ ^ 2 + 2 * (cmCurve B).a₂ * x₁ + (cmCurve B).a₄ - (cmCurve B).a₁ * y₁ =
        3 * x₁ ^ 2 := by
      simp [Sec2_MarkedCurvePoints.model]
    rw [hden, hnum]
    simp only [SlopeCode, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    by_cases hd : 2 * y₁ + B = 0
    · simp [hd]
    · simp only [hd, not_false_eq_true, true_and, false_and, or_false]
      exact ⟨fun h => eq_div_of_mul_eq hd h, fun h => by rw [h, div_mul_cancel₀ _ hd]⟩
  · rw [slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [SlopeCode, hx, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    exact ⟨fun h => eq_div_of_mul_eq hd h, fun h => by rw [h, div_mul_cancel₀ _ hd]⟩

omit [DecidableEq F] in
@[simp] lemma zero_add' (P : Pt B) [DecidableEq F] : (Point.zero : Pt B) + P = P := zero_add P

omit [DecidableEq F] in
@[simp] lemma add_zero' (P : Pt B) [DecidableEq F] : P + (Point.zero : Pt B) = P := add_zero P

/-- The graph of Mathlib's addition on `E_B(F)` in coordinates. -/
theorem add_iff (P Q R : Pt B) : R = P + Q ↔ AddCode B (enc B P) (enc B Q) (enc B R) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · by_cases hxy : x₁ = x₂ ∧ y₁ = -y₂ - B
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl (by simp [Sec2_MarkedCurvePoints.model])]
      rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode, Point.zero_def]
    · have hxy' : ¬(x₁ = x₂ ∧ y₁ = (cmCurve B).toAffine.negY x₂ y₂) := by
        simpa [Sec2_MarkedCurvePoints.model] using hxy
      rw [Point.add_some hxy']
      have hor : x₁ ≠ x₂ ∨ y₁ ≠ -y₂ - B := by tauto
      rcases R with _ | ⟨x, y, h⟩
      · simp only [enc_zero, enc_some, AddCode]
        simp [hxy]
      · simp only [enc_some, Point.some.injEq]
        generalize hℓ : (cmCurve B).toAffine.slope x₁ x₂ y₁ y₂ = ℓ
        have hl : ∀ l, SlopeCode B x₁ x₂ y₁ y₂ l ↔ l = ℓ := fun l => hℓ ▸ slopeCode_iff B hxy
        have hX : (cmCurve B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
          simp [Sec2_MarkedCurvePoints.model]
        have hY : (cmCurve B).toAffine.addY x₁ x₂ y₁ ℓ =
            -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) - B := by
          simp [addY, Sec2_MarkedCurvePoints.model]
        rw [hX, hY]
        unfold AddCode
        constructor
        · rintro ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simpa using hor, ℓ, (hl ℓ).mpr rfl,
            by simp, by simp, by simp⟩))
        · rintro (⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, -, -, h0⟩ | ⟨-, -, -, l, hl', -, h1, h2⟩)
          · simp at h0
          · simp at h0
          · simp at h0
          · obtain rfl := (hl l).mp hl'
            simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, Matrix.cons_val_zero] at h1 h2
            exact ⟨h1, by rw [h2, h1]⟩

variable [NeZero (3 : F)] (hB : B ≠ 0)

theorem add_dioph : (ptCoding B hB).Dioph (fun a : Fin 3 → Pt B => a 2 = a 0 + a 1) :=
  Coding.Dioph.of_code
    (P := fun x => AddCode B (fun r => x (0, r)) (fun r => x (1, r)) (fun r => x (2, r)))
    (by unfold AddCode SlopeCode; dioph)
    fun a => add_iff B (a 0) (a 1) (a 2)

end Addition

/-! ## Relations derived from the group law (over any coding) -/

namespace Coding

variable {k : Type*} [Field k] {α ρ : Type*} {C : Coding k α ρ}

theorem Dioph.add_at [Add α] {ι : Type*} [Finite ι]
    (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) (i j l : ι) :
    C.Dioph (fun a : ι → α => a l = a i + a j) :=
  hadd.pull3 (Rel := fun x y z => z = x + y) i j l

theorem three_nsmul_eq {G : Type*} [AddMonoid G] (T : G) : (3 : ℕ) • T = T + T + T := by
  rw [succ_nsmul, two_nsmul]

variable [Finite ρ]

/-- Multiplication by `3`: `[3] P = Q`. -/
theorem Dioph.triple_of_add [AddMonoid α] (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 2 → α => (3 : ℕ) • a 0 = a 1) := by
  refine (Dioph.exists_one (R := fun a t => t = a 0 + a 0 ∧ a 1 = t + a 0)
    ((hadd.add_at _ _ _).and (hadd.add_at _ _ _))).congr fun a => ?_
  rw [three_nsmul_eq]
  exact ⟨fun ⟨t, ht, h⟩ => by rw [h, ht], fun h => ⟨_, rfl, h.symm⟩⟩

/-- Membership in `Λ = [3] E(F)`. -/
theorem Dioph.mem_three_of_add [AddMonoid α]
    (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 1 → α => ∃ T, (3 : ℕ) • T = a 0) :=
  Dioph.exists_one (R := fun a t => (3 : ℕ) • t = a 0)
    ((hadd.triple_of_add).pull2 (Rel := fun x y => (3 : ℕ) • x = y) _ _)

/-- Negation from addition. -/
theorem Dioph.neg_of_add [AddGroup α] (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 2 → α => a 1 = -a 0) := by
  refine (Dioph.exists_one (R := fun a t => t = t + t ∧ t = a 0 + a 1)
    ((hadd.add_at _ _ _).and (hadd.add_at _ _ _))).congr fun a => ?_
  constructor
  · rintro ⟨t, ht, h⟩
    have : t = 0 := by simpa using ht
    subst this
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  · intro h
    exact ⟨0, by simp, by rw [h, add_neg_cancel]⟩

end Coding

/-! ## Restriction of scalars from `F` to `K` -/

section Restriction

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ιb : Type*} [Fintype ιb]
  (b : Module.Basis ιb K F)

theorem eq_sum_basis_iff (v : F) (c : ιb → K) :
    v = ∑ j, c j • b j ↔ ∀ j, b.repr v j = c j := by
  rw [← b.equivFun_symm_apply, LinearEquiv.eq_symm_apply, funext_iff]
  simp [Module.Basis.equivFun_apply]

variable {α ρ : Type*} [Finite ρ]

theorem dioph_restrict_raw (C : Coding F α ρ) {ι : Type*} [Finite ι] {R : (ι → α) → Prop}
    (h : C.Dioph R) :
    IsDiophantineOn (fun x : ι × (ρ × ιb) → K =>
      ∃ a : ι → α, (∀ i r, b.repr (C.e (a i) r.1) r.2 = x (i, r)) ∧ R a) := by
  have h1 := (dio_restrict (σ := ι × ρ) b h).reindex
    (fun p : (ι × ρ) × ιb => (p.1.1, (p.1.2, p.2)))
  refine h1.congr fun x => exists_congr fun a => and_congr_left' ?_
  simp only [Sec6_FieldRestriction.assemble, Function.comp_apply, eq_sum_basis_iff, Prod.forall]

/-- The `K`-coordinates (in the basis `b`) of a coding over `F`. -/
noncomputable def Coding.restrict (C : Coding F α ρ) : Coding K α (ρ × ιb) where
  e a r := b.repr (C.e a r.1) r.2
  inj _ _ h := C.inj (funext fun r => b.repr.injective (Finsupp.ext fun j =>
    congrFun h (r, j)))
  im := ((dioph_restrict_raw b C (Coding.Dioph.univ (C := C) Unit)).reindex
      (fun r : Unit × (ρ × ιb) => r.2)).congr fun _ =>
    ⟨fun ⟨a, ha, _⟩ => ⟨a (), funext fun r => ha () r⟩,
      fun ⟨a, ha⟩ => ⟨fun _ => a, fun _ r => congrFun ha r, trivial⟩⟩

/-- **Restriction of scalars.** A relation Diophantine over `F` is Diophantine over `K`. -/
theorem Coding.Dioph.restrict {C : Coding F α ρ} {ι : Type*} [Finite ι] {R : (ι → α) → Prop}
    (h : C.Dioph R) : (C.restrict b).Dioph R :=
  dioph_restrict_raw b C h

end Restriction

/-! ## Interpretation of `(ℤ, +, ·)` inside `Λ = ℤ[ζ₃] · P₀` -/

section Interpretation

local notation "R" => AllFieldsH10.AllFieldsCore.EisensteinInt

lemma eis_eq_of_add_self_eq {c d : R} (h : c + c = d + d) : c = d := by
  have h1 := congrArg AllFieldsH10.AllFieldsCore.EisensteinInt.re h
  have h2 := congrArg AllFieldsH10.AllFieldsCore.EisensteinInt.im h
  simp only [AllFieldsH10.AllFieldsCore.EisensteinInt.add_re, AllFieldsH10.AllFieldsCore.EisensteinInt.add_im] at h1 h2
  exact AllFieldsH10.AllFieldsCore.EisensteinInt.ext (by omega) (by omega)

lemma eis_intCast_re (n : ℤ) : ((n : R)).re = n := rfl
lemma eis_intCast_im (n : ℤ) : ((n : R)).im = 0 := rfl

/-- The positive-existential formula for `ℤ ⊂ ℤ[ζ₃]`; it is literally the formula
`Sec6_ZinEisenstein.IsRationalIntPE`, so `Sec6_ZinEisenstein.isRationalIntPE_iff`
discharges the hypothesis `hZ` below. -/
def PellFormula (z : R) : Prop :=
  z = 0 ∨
  ∃ x y q u v w a b c : R,
    x ^ 2 - 2 * y ^ 2 = 1 ∧
    y * a = (2 * b - 1) * (3 * c - 1) ∧
    y = z * q ∧
    u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1 ∧
    z - v = 4 * y ^ 2 * w

/-- The Pell formula flattened into atomic graphs `Mul a b c` (`c = a b`), `Add a b c`
(`c = a + b`), `One o` and `Zero z`, all variables ranging over `L`. -/
def PellShape {β : Type*} (L : β → Prop) (Mul Add : β → β → β → Prop) (One Zero : β → Prop)
    (z : β) : Prop :=
  Zero z ∨
  ∃ x, L x ∧ ∃ y, L y ∧ ∃ q, L q ∧ ∃ u, L u ∧ ∃ v, L v ∧ ∃ w, L w ∧ ∃ a, L a ∧ ∃ b, L b ∧
  ∃ c, L c ∧ ∃ o, L o ∧ One o ∧
  -- `x² = 1 + 2 y²`
  ∃ x2, L x2 ∧ Mul x x x2 ∧ ∃ y2, L y2 ∧ Mul y y y2 ∧ ∃ s1, L s1 ∧ Add o y2 s1 ∧
  Add s1 y2 x2 ∧
  -- `y a = (2 b - 1)(3 c - 1)`
  ∃ m, L m ∧ Mul y a m ∧ ∃ b1, L b1 ∧ ∃ bb, L bb ∧ Add b b bb ∧ Add b1 o bb ∧
  ∃ c1, L c1 ∧ ∃ cc, L cc ∧ Add c c cc ∧ ∃ ccc, L ccc ∧ Add cc c ccc ∧ Add c1 o ccc ∧
  Mul b1 c1 m ∧
  -- `y = z q`
  Mul z q y ∧
  -- `u² = 1 + 2 (2 x y v)²`
  ∃ u2, L u2 ∧ Mul u u u2 ∧ ∃ xy, L xy ∧ Mul x y xy ∧ ∃ xyv, L xyv ∧ Mul xy v xyv ∧
  ∃ t, L t ∧ Add xyv xyv t ∧ ∃ t2, L t2 ∧ Mul t t t2 ∧ ∃ s2, L s2 ∧ Add o t2 s2 ∧
  Add s2 t2 u2 ∧
  -- `z = v + 4 y² w`
  ∃ g, L g ∧ Mul y2 w g ∧ ∃ g2, L g2 ∧ Add g g g2 ∧ ∃ g4, L g4 ∧ Add g2 g2 g4 ∧ Add v g4 z

/-- Transport of `PellShape` along a bijection onto `L` respecting the atoms. -/
theorem pellShape_transfer {β γ : Type*} (φ : γ → β) (L : β → Prop)
    (Mb Ab : β → β → β → Prop) (Ob Zb : β → Prop) (Mr Ar : γ → γ → γ → Prop) (Or Zr : γ → Prop)
    (hL : ∀ (Φ : β → Prop), (∃ X, L X ∧ Φ X) ↔ ∃ r, Φ (φ r))
    (hM : ∀ a b c, Mb (φ a) (φ b) (φ c) ↔ Mr a b c) (hA : ∀ a b c, Ab (φ a) (φ b) (φ c) ↔ Ar a b c)
    (hO : ∀ a, Ob (φ a) ↔ Or a) (hZ : ∀ a, Zb (φ a) ↔ Zr a) (z : γ) :
    PellShape L Mb Ab Ob Zb (φ z) ↔ PellShape (fun _ => True) Mr Ar Or Zr z := by
  simp only [PellShape, hL, hM, hA, hO, hZ, true_and]

/-- The ring version of `PellShape` is the Pell formula. -/
theorem pellShape_ring_iff (z : R) :
    PellShape (fun _ => True) (fun a b c => c = a * b) (fun a b c => c = a + b) (fun o => o = 1)
      (fun z => z = z + z) z ↔ PellFormula z := by
  simp only [PellShape, PellFormula, true_and]
  constructor
  · rintro (h0 | ⟨x, y, q, u, v, w, a, b, c, o, rfl, x2, rfl, y2, rfl, s1, rfl, hx2, m, rfl,
      b1, bb, rfl, hbb, c1, cc, rfl, ccc, rfl, hccc, hm, hy, u2, rfl, xy, rfl, xyv, rfl, t, rfl,
      t2, rfl, s2, rfl, hu2, g, rfl, g2, rfl, g4, rfl, hz⟩)
    · left
      linear_combination -h0
    · right
      have hb1 : b1 = 2 * b - 1 := by linear_combination -hbb
      have hc1 : c1 = 3 * c - 1 := by linear_combination -hccc
      subst hb1 hc1
      exact ⟨x, y, q, u, v, w, a, b, c, by linear_combination hx2, hm, hy,
        by linear_combination hu2, by linear_combination hz⟩
  · rintro (h0 | ⟨x, y, q, u, v, w, a, b, c, h1, h2, h3, h4, h5⟩)
    · left
      rw [h0]
      ring
    · right
      refine ⟨x, y, q, u, v, w, a, b, c, 1, rfl, _, rfl, _, rfl, _, rfl, ?_, _, rfl,
        2 * b - 1, _, rfl, by ring, 3 * c - 1, _, rfl, _, rfl, by ring, h2, h3, _, rfl, _, rfl,
        _, rfl, _, rfl, _, rfl, _, rfl, ?_, _, rfl, _, rfl, _, rfl, ?_⟩
      · linear_combination h1
      · linear_combination h4
      · linear_combination h5

variable {α : Type*} [AddCommGroup α] (P Q : α)

/-- `a + b ω ↦ a • P + b • Q`: the identification `ℤ[ζ₃] ≅ Λ` given by a CM basis. -/
def phi : R →+ α where
  toFun z := z.re • P + z.im • Q
  map_zero' := by simp
  map_add' z w := by
    simp only [AllFieldsH10.AllFieldsCore.EisensteinInt.add_re, AllFieldsH10.AllFieldsCore.EisensteinInt.add_im,
      add_zsmul]
    abel

theorem phi_apply (z : R) : phi P Q z = z.re • P + z.im • Q := rfl

theorem phi_intCast (n : ℤ) : phi P Q n = n • P := by
  rw [phi_apply, eis_intCast_re, eis_intCast_im, zero_smul, add_zero]

theorem phi_one : phi P Q 1 = P := by
  simpa using phi_intCast P Q 1

variable {P Q}

theorem phi_injective (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) :
    Function.Injective (phi P Q) := by
  intro z w h
  have := @hinj (z.re, z.im) (w.re, w.im) h
  simp only [Prod.mk.injEq] at this
  exact AllFieldsH10.AllFieldsCore.EisensteinInt.ext this.1 this.2

variable (P Q)

/-- Membership in `Λ = φ(ℤ[ζ₃])`. -/
def InLam (A : α) : Prop := ∃ z, A = phi P Q z

/-- The graph of `ℤ[ζ₃]`-multiplication transported to `Λ`. -/
def MulG (A B C : α) : Prop := ∃ z w, A = phi P Q z ∧ B = phi P Q w ∧ C = phi P Q (z * w)

theorem exists_inLam (Φ : α → Prop) : (∃ X, InLam P Q X ∧ Φ X) ↔ ∃ r, Φ (phi P Q r) :=
  ⟨fun ⟨_, ⟨r, hr⟩, h⟩ => ⟨r, hr ▸ h⟩, fun ⟨r, h⟩ => ⟨_, ⟨r, rfl⟩, h⟩⟩

theorem inLam_iff_mem_three (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔
      ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) (A : α) :
    (∃ T : α, (3 : ℕ) • T = A) ↔ InLam P Q A := by
  rw [hΛ]
  exact ⟨fun ⟨v, hv⟩ => ⟨⟨v.1, v.2⟩, hv.symm⟩, fun ⟨z, hz⟩ => ⟨(z.re, z.im), hz.symm⟩⟩

variable {P Q}

theorem mulG_phi (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (a b c : R) :
    MulG P Q (phi P Q a) (phi P Q b) (phi P Q c) ↔ c = a * b := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨z, w, hz, hw, hc⟩
    rw [inj hz, inj hw]
    exact inj hc
  · rintro rfl
    exact ⟨a, b, rfl, rfl, rfl⟩

theorem add_phi (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (a b c : R) :
    phi P Q c = phi P Q a + phi P Q b ↔ c = a + b := by
  rw [← map_add]
  exact (phi_injective hinj).eq_iff

/-- The polarization formula on `Λ` defining the graph of multiplication from squaring. -/
def MulFormula (Sq : α → α → Prop) (A B C : α) : Prop :=
  InLam P Q A ∧ InLam P Q B ∧ InLam P Q C ∧
  ∃ S, InLam P Q S ∧ S = A + B ∧ ∃ T, InLam P Q T ∧ Sq S T ∧
  ∃ U, InLam P Q U ∧ Sq A U ∧ ∃ V, InLam P Q V ∧ Sq B V ∧
  ∃ W, InLam P Q W ∧ W = U + V ∧ ∃ X, InLam P Q X ∧ X = W + C ∧ T = X + C

/-- **Polarization** `2ab = (a + b)² - a² - b²`. -/
theorem mulFormula_iff (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSq : ∀ z w : R, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) (A B C : α) :
    MulFormula (P := P) (Q := Q) Sq A B C ↔ MulG P Q A B C := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, _, ⟨s, rfl⟩, hS, _, ⟨t, rfl⟩, hT, _, ⟨u, rfl⟩, hU,
      _, ⟨v, rfl⟩, hV, _, ⟨w, rfl⟩, hW, _, ⟨x, rfl⟩, hX, hTX⟩
    rw [add_phi hinj] at hS hW hX hTX
    rw [hSq] at hT hU hV
    subst hS hT hU hV hW hX
    refine (mulG_phi hinj a b c).mpr (eis_eq_of_add_self_eq ?_)
    linear_combination -hTX
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    refine ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨_, rfl⟩, phi P Q (a + b), ⟨_, rfl⟩, map_add _ _ _,
      phi P Q ((a + b) ^ 2), ⟨_, rfl⟩, (hSq _ _).mpr rfl, phi P Q (a ^ 2), ⟨_, rfl⟩,
      (hSq _ _).mpr rfl, phi P Q (b ^ 2), ⟨_, rfl⟩, (hSq _ _).mpr rfl, phi P Q (a ^ 2 + b ^ 2),
      ⟨_, rfl⟩, map_add _ _ _, phi P Q (a ^ 2 + b ^ 2 + a * b), ⟨_, rfl⟩, map_add _ _ _, ?_⟩
    rw [← map_add]
    congr 1
    ring

/-- The Pell formula on `Λ`. -/
def PtPell (A : α) : Prop :=
  PellShape (InLam P Q) (MulG P Q) (fun A B C => C = A + B) (fun X => X = P) (fun X => X = X + X) A

theorem ptPell_phi_iff (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (z : R) :
    PtPell (P := P) (Q := Q) (phi P Q z) ↔ PellFormula z := by
  rw [PtPell, pellShape_transfer (phi P Q) (InLam P Q) _ _ _ _
    (fun a b c => c = a * b) (fun a b c => c = a + b) (fun o => o = 1) (fun z => z = z + z)
    (exists_inLam P Q) (mulG_phi hinj) (add_phi hinj) ?_ ?_ z, pellShape_ring_iff]
  · intro a
    exact ⟨fun h => phi_injective hinj (h.trans (phi_one P Q).symm),
      fun h => h ▸ phi_one P Q⟩
  · intro a
    exact add_phi hinj a a a

end Interpretation

/-! ## Diophantine definability of the interpreted structures -/

section InterpretationDioph

local notation "𝓔" => AllFieldsH10.AllFieldsCore.EisensteinInt

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}
  {P Q : α}

theorem mulG_phi_left (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (a b : 𝓔) (Z : α) : MulG P Q (phi P Q a) (phi P Q b) Z ↔ Z = phi P Q (a * b) := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨z, w, hz, hw, rfl⟩
    rw [inj hz, inj hw]
  · rintro rfl
    exact ⟨a, b, rfl, rfl, rfl⟩

/-- `Λ` is Diophantine (as `[3] E(F)`), in its `ℤ[ζ₃]`-parametrized form. -/
theorem inLam_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) :
    C.Dioph (fun a : Fin 1 → α => InLam P Q (a 0)) :=
  hadd.mem_three_of_add.congr fun a => inLam_iff_mem_three P Q hΛ (a 0)

/-- **The graph of `ℤ[ζ₃]`-multiplication on `Λ` is Diophantine** (polarization). -/
theorem mulG_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) :
    C.Dioph (fun a : Fin 3 → α => MulG P Q (a 0) (a 1) (a 2)) := by
  have hL := inLam_dioph hadd hΛ
  refine Coding.Dioph.congr
    (R := fun a => MulFormula (P := P) (Q := Q) Sq (a 0) (a 1) (a 2)) ?_
    fun a => mulFormula_iff hinj Sq hSq _ _ _
  unfold MulFormula
  repeat (first
    | exact hL.pull1 (Rel := InLam P Q) _
    | exact hSqD.pull2 (Rel := Sq) _ _
    | exact hadd.add_at _ _ _
    | apply Coding.Dioph.and
    | (apply Coding.Dioph.exists_one; beta_reduce))

/-- **The rational integers `ℤ · P ⊂ Λ` are Diophantine** (Pell formula). -/
theorem zset_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hP : C.Dioph (fun a : Fin 1 → α => a 0 = P))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : 𝓔, PellFormula z ↔ ∃ n : ℤ, z = n) :
    C.Dioph (fun a : Fin 1 → α => ∃ n : ℤ, a 0 = n • P) := by
  have hL := inLam_dioph hadd hΛ
  have hM := mulG_dioph hadd hΛ hinj Sq hSqD hSq
  refine Coding.Dioph.congr
    (R := fun a => InLam P Q (a 0) ∧ PtPell (P := P) (Q := Q) (a 0)) ?_ fun a => ?_
  · unfold PtPell PellShape
    repeat (first
      | exact hL.pull1 (Rel := InLam P Q) _
      | exact hM.pull3 (Rel := MulG P Q) _ _ _
      | exact hP.pull1 (Rel := fun X => X = P) _
      | exact hadd.add_at _ _ _
      | apply Coding.Dioph.and
      | apply Coding.Dioph.or
      | (apply Coding.Dioph.exists_one; beta_reduce))
  · constructor
    · rintro ⟨⟨z, hz⟩, h⟩
      rw [hz] at h ⊢
      obtain ⟨n, rfl⟩ := (hZ z).mp ((ptPell_phi_iff hinj z).mp h)
      exact ⟨n, phi_intCast P Q n⟩
    · rintro ⟨n, hn⟩
      rw [hn, ← phi_intCast P Q n]
      exact ⟨⟨_, rfl⟩, (ptPell_phi_iff hinj _).mpr ((hZ _).mpr ⟨n, rfl⟩)⟩

/-- **The interpreted ring `(ℤ, +, ·)` on `ℤ · P ⊂ Λ` is Diophantine**: its domain, the graph
of addition and the graph of multiplication. -/
theorem intRing_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hP : C.Dioph (fun a : Fin 1 → α => a 0 = P))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : 𝓔, PellFormula z ↔ ∃ n : ℤ, z = n) :
    C.Dioph (fun a : Fin 1 → α => ∃ n : ℤ, a 0 = n • P) ∧
    C.Dioph (fun a : Fin 3 → α =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    C.Dioph (fun a : Fin 3 → α =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  have hZs := zset_dioph hadd hP hΛ hinj Sq hSqD hSq hZ
  have hM := mulG_dioph hadd hΛ hinj Sq hSqD hSq
  have h0 := hZs.pull1 (Rel := fun X => ∃ n : ℤ, X = n • P) (0 : Fin 3)
  have h1 := hZs.pull1 (Rel := fun X => ∃ n : ℤ, X = n • P) (1 : Fin 3)
  refine ⟨hZs, ((h0.and h1).and (hadd.add_at 0 1 2)).congr fun a => ?_,
    ((h0.and h1).and (hM.pull3 (Rel := MulG P Q) 0 1 2)).congr fun a => ?_⟩
  · constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, h⟩
      exact ⟨m, n, hm, hn, by rw [h, hm, hn, add_zsmul]⟩
    · rintro ⟨m, n, hm, hn, h⟩
      exact ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, by rw [h, hm, hn, add_zsmul]⟩
  · have key : ∀ m n : ℤ, MulG P Q (m • P) (n • P) (a 2) ↔ a 2 = (m * n) • P := by
      intro m n
      rw [← phi_intCast P Q m, ← phi_intCast P Q n, mulG_phi_left hinj, ← phi_intCast P Q,
        Int.cast_mul]
    constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, h⟩
      rw [hm, hn, key] at h
      exact ⟨m, n, hm, hn, h⟩
    · rintro ⟨m, n, hm, hn, h⟩
      refine ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ?_⟩
      rw [hm, hn, key]
      exact h

end InterpretationDioph

/-! ## The marked carrier: everything over `K` -/

section MarkedCarrierAllK

variable {K : Type} [Field K] (E : MarkedCarrierAllK K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K E.F)

/-- The coding of `E_B(F)` by `F³` (flag, `x`, `y`). -/
noncomputable def pointCodingF : Coding E.F E.points (Fin 3) :=
  ptCoding E.B E.B_ne_zero

/-- The coding of `E_B(F)` by `K^{3 [F : K]}`: the `b`-coordinates of `(flag, x, y)`. -/
noncomputable def pointCodingK : Coding K E.points (Fin 3 × ιb) :=
  (pointCodingF E).restrict b

/-- **The graph of addition on `E_B(F)` is Diophantine over `F`.** -/
theorem add_diophF :
    (pointCodingF E).Dioph (fun a : Fin 3 → E.points => a 2 = a 0 + a 1) := by
  classical
  exact add_dioph E.B E.B_ne_zero

/-- **Negation, `[3]`, `Λ = [3] E_B(F)` and the CM action are Diophantine over `F`.** -/
theorem neg_diophF : (pointCodingF E).Dioph (fun a : Fin 2 → E.points => a 1 = -a 0) :=
  (add_diophF E).neg_of_add

theorem triple_diophF :
    (pointCodingF E).Dioph (fun a : Fin 2 → E.points => (3 : ℕ) • a 0 = a 1) :=
  (add_diophF E).triple_of_add

theorem lambda_diophF :
    (pointCodingF E).Dioph (fun a : Fin 1 → E.points => ∃ T : E.points, (3 : ℕ) • T = a 0) :=
  (add_diophF E).mem_three_of_add

theorem cm_diophF :
    (pointCodingF E).Dioph (fun a : Fin 2 → E.points => E.CMCoordinates (a 0) (a 1)) := by
  refine (cm_dioph E.B E.B_ne_zero E.zeta).congr fun a => ?_
  rcases a 0 with _ | ⟨x, y, h⟩ <;> rcases a 1 with _ | ⟨x', y', h'⟩ <;> rfl

/-- **The graph of addition on `E_B(F)` is Diophantine over `K`.** -/
theorem add_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => a 2 = a 0 + a 1) :=
  (add_diophF E).restrict b

/-- **The set of points of `E_B(F)` is Diophantine over `K`.** -/
theorem points_diophK :
    IsDiophantineOn (fun v : Fin 3 × ιb → K => ∃ P : E.points, (pointCodingK E b).e P = v) :=
  (pointCodingK E b).im

/-- **Negation is Diophantine over `K`.** -/
theorem neg_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => a 1 = -a 0) :=
  (add_diophK E b).neg_of_add

/-- **Multiplication by `3` is Diophantine over `K`.** -/
theorem triple_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => (3 : ℕ) • a 0 = a 1) :=
  (add_diophK E b).triple_of_add

/-- **`Λ = [3] E_B(F)` is Diophantine over `K`.** -/
theorem lambda_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ T : E.points, (3 : ℕ) • T = a 0) :=
  (add_diophK E b).mem_three_of_add

/-- **The CM action `[ζ₃]` is Diophantine over `K`.** -/
theorem cm_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => E.CMCoordinates (a 0) (a 1)) :=
  (cm_diophF E).restrict b

/-- **Fixed points are Diophantine over `K`.** -/
theorem const_diophK (P₀ : E.points) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => a 0 = P₀) :=
  (const_dioph E.B E.B_ne_zero P₀).restrict b

/-- **Interpretation of `ℤ[ζ₃]` and of `(ℤ, +, ·)` in `Λ`, Diophantine over `K`.**
Given a CM basis `P, Q` of `Λ = [3] E_B(F)`, a squaring relation `Sq` on `Λ` that is
Diophantine over `K`, and the Pell definition of `ℤ ⊂ ℤ[ζ₃]`
(`hZ := Sec6_ZinEisenstein.isRationalIntPE_iff`), the graph of `ℤ[ζ₃]`-multiplication on `Λ`,
the subgroup `ℤ · P`, and the graphs of `+` and `·` on `ℤ · P` are all Diophantine over `K`. -/
theorem interpretation_diophK (P Q : E.points)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (hΛ : ∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (Sq : E.points → E.points → Prop)
    (hSqD : (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)))
    (hSq : ∀ z w : AllFieldsH10.AllFieldsCore.EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : AllFieldsH10.AllFieldsCore.EisensteinInt, PellFormula z ↔ ∃ n : ℤ, z = n) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) :=
  ⟨inLam_dioph (add_diophK E b) hΛ,
    mulG_dioph (add_diophK E b) hΛ hinj Sq hSqD hSq,
    intRing_dioph (add_diophK E b) (const_diophK E b P) hΛ hinj Sq hSqD hSq hZ⟩

/-- The same conclusion directly from `ConcreteCMRankOneAllK E`. -/
theorem interpretation_diophK_of_concreteCMRankOne (hE : ConcreteCMRankOneAllK E) :
    ∃ P Q : E.points, P ≠ 0 ∧
      Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ∧
      (∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) ∧
      ∀ (Sq : E.points → E.points → Prop),
        (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)) →
        (∀ z w : AllFieldsH10.AllFieldsCore.EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) →
        (∀ z : AllFieldsH10.AllFieldsCore.EisensteinInt, PellFormula z ↔ ∃ n : ℤ, z = n) →
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hP, hinj, hΛ, -⟩ := hE
  exact ⟨P, Q, hP, hinj, hΛ, fun Sq hSqD hSq hZ =>
    interpretation_diophK E b P Q hinj hΛ Sq hSqD hSq hZ⟩

end MarkedCarrierAllK

end AllFieldsH10.AllFieldsCore.Sec6_EllipticDiophantine


end


/-! # §6: `ℤ` is positive-existentially definable in `ℤ[ζ₃]` -/

section


set_option autoImplicit false

/-!
# Section 6 — Proposition 6.3: `ℤ` is positive-existentially definable in `ℤ[ζ₃]`

Unconditional, pure-Mathlib formalization of Proposition `prop:denef-lipshitz` of
`paper/totally-real-h10.tex` (Hasse unit index and Pell integrality over `R = ℤ[ζ₃]`),
items (2) and (3).

* `pell_unit_in_Z`: every solution `(x, y) ∈ R²` of `x² - 2y² = 1` lies in `ℤ²`.
  Proof: writing `x = (A + b√-3)/2`, `y = (C + d√-3)/2` and `N := b² - 2d²`, the Pell
  equation becomes `A² - 2C² = 4 + 3N`, `Ab = 2Cd`; multiplicativity of the norm of
  `ℤ[√2]` gives `(4 + 3N)·N = -2(Ad - Cb)² ≤ 0`, so `N ∈ {-1, 0}`; `N = -1` is
  impossible by parity and `N = 0` forces `b = d = 0` (irrationality of `√2`).
  This is the elementary shadow of the Hasse unit index `Q(ℚ(√2, √-3)) = 1`.
* `IsRationalIntPE`: an explicit positive-existential ring formula over `R`
  (only `+`, `*`, `=`, integer constants, `∃` over `R`, `∨`, `∧`).
  The non-vanishing `y ≠ 0` of the paper is expressed positively by Denef's trick
  `∃ a b c, y·a = (2b - 1)(3c - 1)`.
* `isRationalIntPE_iff`: `IsRationalIntPE z ↔ ∃ n : ℤ, z = n` (soundness and completeness,
  including the congruence `v_k ≡ k (mod 4y²)` for the Pell sequence
  `(1 + 4y² + 2xy√2)^k = u_k + 2xy v_k √2`, proved by induction from the recurrence
  `u_{k+1} = A u_k + D v_k`, `v_{k+1} = u_k + A v_k` with `A ≡ 1`, `D ≡ 0 (mod 4y²)`,
  and the norm bound `¾ b² ≤ N(z) ≤ y²`). Completeness obtains the first Pell solution with
  `z ∣ y`, `y ≠ 0` from Mathlib's `Pell.exists_of_not_isSquare` applied to `d = 2z²`.
-/

namespace AllFieldsH10.AllFieldsCore.Sec6_ZinEisenstein

open AllFieldsH10.AllFieldsCore AllFieldsH10.AllFieldsCore.EisensteinInt

local notation "R" => EisensteinInt

/-! ## Coordinate lemmas -/

lemma two_re : (2 : R).re = 2 := rfl
lemma two_im : (2 : R).im = 0 := rfl
lemma three_re : (3 : R).re = 3 := rfl
lemma three_im : (3 : R).im = 0 := rfl

lemma intCast_re' (n : ℤ) : ((n : R)).re = n := rfl
lemma intCast_im' (n : ℤ) : ((n : R)).im = 0 := rfl

lemma eq_intCast_iff (z : R) (n : ℤ) : z = (n : R) ↔ z.re = n ∧ z.im = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]

lemma exists_intCast_iff (z : R) : (∃ n : ℤ, z = (n : R)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨n, rfl⟩; rfl
  · intro h; exact ⟨z.re, (eq_intCast_iff z z.re).2 ⟨rfl, h⟩⟩

lemma sq_re (x : R) : (x ^ 2).re = x.re * x.re - x.im * x.im := by
  rw [pow_two]; rfl
lemma sq_im (x : R) : (x ^ 2).im = x.re * x.im + x.im * x.re - x.im * x.im := by
  rw [pow_two]; rfl

lemma intCast_mul_re (n : ℤ) (w : R) : ((n : R) * w).re = n * w.re := by
  simp [mul_re]
lemma intCast_mul_im (n : ℤ) (w : R) : ((n : R) * w).im = n * w.im := by
  simp [mul_im]

/-- The integer cast into `R` is a ring hom; we use `Int.cast` lemmas through it. -/
lemma cast_eq (n : ℤ) : (Int.castRingHom R n) = (n : R) := rfl

/-! ## The Eisenstein norm -/

/-- `N(a + bω) = a² - ab + b²`. -/
def nrm (z : R) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

lemma nrm_mul (z w : R) : nrm (z * w) = nrm z * nrm w := by
  simp only [nrm, mul_re, mul_im]; ring

lemma four_nrm (z : R) : 4 * nrm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  unfold nrm; ring

lemma nrm_nonneg (z : R) : 0 ≤ nrm z := by
  have := four_nrm z; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma eq_zero_of_nrm_eq_zero (z : R) (h : nrm z = 0) : z = 0 := by
  have h4 := four_nrm z
  have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have hre : z.re = 0 := by
    rw [him] at h4; nlinarith [sq_nonneg (2 * z.re)]
  ext <;> simp [hre, him]

lemma nrm_intCast (n : ℤ) : nrm (n : R) = n ^ 2 := by
  simp [nrm]

/-! ## Irrationality of `√2` in the form `r² = 2s² ⇒ s = 0` -/

lemma eq_zero_of_sq_eq_two_mul_sq_aux :
    ∀ (n : ℕ) (r s : ℤ), s.natAbs ≤ n → r ^ 2 = 2 * s ^ 2 → s = 0 := by
  intro n
  induction n with
  | zero => intro r s hs _; omega
  | succ n ih =>
    intro r s hs h
    have hr : Even r := by
      have : Even (r ^ 2) := ⟨s ^ 2, by rw [h]; ring⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨r', rfl⟩ := hr
    have h' : s ^ 2 = 2 * r' ^ 2 := by nlinarith
    have hs2 : Even s := by
      have : Even (s ^ 2) := ⟨r' ^ 2, by rw [h']; ring⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨s', rfl⟩ := hs2
    have h'' : r' ^ 2 = 2 * s' ^ 2 := by nlinarith
    have : s' = 0 := ih r' s' (by omega) h''
    omega

lemma eq_zero_of_sq_eq_two_mul_sq {r s : ℤ} (h : r ^ 2 = 2 * s ^ 2) : s = 0 :=
  eq_zero_of_sq_eq_two_mul_sq_aux _ r s le_rfl h

lemma not_isSquare_two_mul_sq {n : ℤ} (hn : n ≠ 0) : ¬ IsSquare (2 * n ^ 2) := by
  rintro ⟨r, hr⟩
  exact hn (eq_zero_of_sq_eq_two_mul_sq (r := r) (by rw [hr]; ring))

/-! ## Proposition 6.3 (2): Pell integrality over `ℤ[ζ₃]` -/

/-- The integer core of Pell integrality: if `x = a + bω`, `y = c + dω` solve
`x² - 2y² = 1` coordinatewise, then `b = d = 0`. -/
lemma pell_coords (a b c d : ℤ)
    (h1 : a * a - b * b - 2 * (c * c - d * d) = 1)
    (h2 : a * b + b * a - b * b - 2 * (c * d + d * c - d * d) = 0) :
    b = 0 ∧ d = 0 := by
  set N := b ^ 2 - 2 * d ^ 2 with hN
  set T := (2 * a - b) * d - (2 * c - d) * b with hT
  have key : (4 + 3 * N) * N = -2 * T ^ 2 := by
    rw [hN, hT]
    linear_combination (-4 * (b ^ 2 - 2 * d ^ 2)) * h1
      + (2 * a * b - b ^ 2 - 4 * c * d + 2 * d ^ 2 + 2 * (b ^ 2 - 2 * d ^ 2)) * h2
  have hle : (4 + 3 * N) * N ≤ 0 := by rw [key]; nlinarith [sq_nonneg T]
  have hN0 : N = 0 ∨ N = -1 := by
    rcases lt_trichotomy N 0 with h | h | h
    · right
      by_contra hne
      have : N ≤ -2 := by omega
      nlinarith
    · left; exact h
    · exfalso; nlinarith
  rcases hN0 with h0 | h0
  · have hd : d = 0 := eq_zero_of_sq_eq_two_mul_sq (r := b) (by rw [hN] at h0; linarith)
    subst hd
    have : b ^ 2 = 0 := by rw [hN] at h0; linarith
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this, rfl⟩
  · exfalso
    rw [h0] at key
    have : 2 * T ^ 2 = 1 := by linarith
    omega

/-- **Proposition 6.3 (2).** Every solution `(x, y) ∈ ℤ[ζ₃]²` of `x² - 2y² = 1`
lies in `ℤ²`. -/
theorem pell_unit_in_Z (x y : EisensteinInt) (h : x ^ 2 - 2 * y ^ 2 = 1) :
    (∃ a : ℤ, x = (a : EisensteinInt)) ∧ (∃ b : ℤ, y = (b : EisensteinInt)) := by
  have hre := congrArg EisensteinInt.re h
  have him := congrArg EisensteinInt.im h
  simp only [sub_re, sub_im, mul_re, mul_im, sq_re, sq_im, two_re, two_im, one_re,
    one_im] at hre him
  have h1 : x.re * x.re - x.im * x.im - 2 * (y.re * y.re - y.im * y.im) = 1 := by
    linarith
  have h2 : x.re * x.im + x.im * x.re - x.im * x.im
      - 2 * (y.re * y.im + y.im * y.re - y.im * y.im) = 0 := by linarith
  obtain ⟨hb, hd⟩ := pell_coords _ _ _ _ h1 h2
  exact ⟨(exists_intCast_iff x).2 hb, (exists_intCast_iff y).2 hd⟩

/-! ## Positive-existential non-vanishing (Denef's trick) -/

lemma two_mul_sub_one_ne_zero (b : R) : 2 * b - 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [sub_re, mul_re, two_re, two_im, one_re, zero_re] at this
  omega

lemma three_mul_sub_one_ne_zero (c : R) : 3 * c - 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [sub_re, mul_re, three_re, three_im, one_re, zero_re] at this
  omega

lemma ne_zero_of_denef {y a b c : R} (h : y * a = (2 * b - 1) * (3 * c - 1)) : y ≠ 0 := by
  rintro rfl
  rw [zero_mul] at h
  have hn := congrArg nrm h.symm
  rw [nrm_mul] at hn
  have h0 : nrm (0 : R) = 0 := by simp [nrm]
  rw [h0] at hn
  rcases mul_eq_zero.mp hn with h' | h'
  · exact two_mul_sub_one_ne_zero b (eq_zero_of_nrm_eq_zero _ h')
  · exact three_mul_sub_one_ne_zero c (eq_zero_of_nrm_eq_zero _ h')

/-- Every nonzero integer divides some `(2b - 1)(3c - 1)` with `b, c ∈ ℤ`. -/
lemma denef_int {Y : ℤ} (hY : Y ≠ 0) :
    ∃ a b c : ℤ, Y * a = (2 * b - 1) * (3 * c - 1) := by
  obtain ⟨k, m, ⟨j, hj⟩, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hY)
  obtain ⟨t, ht⟩ : (3 : ℤ) ∣ 4 ^ k - 1 := by
    have := sub_dvd_pow_sub_pow (4 : ℤ) 1 k
    simpa using this
  have h4 : (4 : ℤ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hcast : (Y.natAbs : ℤ) = 2 ^ k * (2 * j + 1) := by
    rw [hkm, hj]; push_cast; ring
  rcases Int.natAbs_eq Y with hY' | hY'
  · refine ⟨-(2 ^ k), j + 1, -t, ?_⟩
    rw [hY', hcast]
    linear_combination (2 * (j : ℤ) + 1) * h4 - (2 * (j : ℤ) + 1) * ht
  · refine ⟨2 ^ k, j + 1, -t, ?_⟩
    rw [hY', hcast]
    linear_combination (2 * (j : ℤ) + 1) * h4 - (2 * (j : ℤ) + 1) * ht

/-! ## Pell sequence and the congruence `v_k ≡ k (mod A - 1)` -/

/-- `(A + B√2)^k = u_k + B v_k √2`, encoded with `D = 2B²`:
`u_{k+1} = A u_k + D v_k`, `v_{k+1} = u_k + A v_k`. -/
def pellSeq (A D : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (A * (pellSeq A D k).1 + D * (pellSeq A D k).2,
              (pellSeq A D k).1 + A * (pellSeq A D k).2)

lemma pellSeq_norm (A D : ℤ) (hAD : A ^ 2 - D = 1) (k : ℕ) :
    (pellSeq A D k).1 ^ 2 - D * (pellSeq A D k).2 ^ 2 = 1 := by
  induction k with
  | zero => simp [pellSeq]
  | succ k ih =>
    simp only [pellSeq]
    set u := (pellSeq A D k).1
    set v := (pellSeq A D k).2
    linear_combination ih + (u ^ 2 - D * v ^ 2) * hAD

lemma pellSeq_cong (A D : ℤ) (hAD : A ^ 2 - D = 1) (k : ℕ) :
    (A - 1) ∣ (pellSeq A D k).1 - 1 ∧ (A - 1) ∣ (pellSeq A D k).2 - k := by
  induction k with
  | zero => simp [pellSeq]
  | succ k ih =>
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih
    simp only [pellSeq]
    set u := (pellSeq A D k).1
    set v := (pellSeq A D k).2
    have hD : D = (A - 1) * (A + 1) := by linear_combination -hAD
    constructor
    · exact ⟨A * p + 1 + (A + 1) * v, by rw [hD]; linear_combination A * hp⟩
    · exact ⟨p + v + q, by push_cast; linear_combination hp + hq⟩

/-! ## Proposition 6.3 (3): positive-existential definition of `ℤ` in `ℤ[ζ₃]` -/

/-- **Genuine positive-existential definition of `ℤ ⊂ ℤ[ζ₃]`** (ring language only):
`z = 0`, or there are `x y q u v w a b c ∈ R` with
`x² - 2y² = 1`, `y·a = (2b - 1)(3c - 1)` (i.e. `y ≠ 0`), `y = z q`,
`u² - 2(2xyv)² = 1`, and `z - v = 4y²w`. -/
def IsRationalIntPE (z : EisensteinInt) : Prop :=
  z = 0 ∨
  ∃ x y q u v w a b c : EisensteinInt,
    x ^ 2 - 2 * y ^ 2 = 1 ∧
    y * a = (2 * b - 1) * (3 * c - 1) ∧
    y = z * q ∧
    u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1 ∧
    z - v = 4 * y ^ 2 * w

/-- Soundness of the second branch. -/
lemma sound {z x y q u v w a b c : R}
    (hP : x ^ 2 - 2 * y ^ 2 = 1) (hD : y * a = (2 * b - 1) * (3 * c - 1))
    (hq : y = z * q) (hP2 : u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1)
    (hw : z - v = 4 * y ^ 2 * w) : z.im = 0 := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := pell_unit_in_Z x y hP
  have hY : Y ≠ 0 := by
    rintro rfl; exact ne_zero_of_denef hD rfl
  have hXY : X ^ 2 = 1 + 2 * Y ^ 2 := by
    have := congrArg EisensteinInt.re hP
    simp only [sub_re, mul_re, sq_re, two_re, two_im, intCast_re', intCast_im',
      one_re] at this
    linarith
  have hX : X ≠ 0 := by rintro rfl; nlinarith [sq_nonneg Y]
  -- `v` is an integer
  obtain ⟨_, ⟨T, hT⟩⟩ := pell_unit_in_Z u _ hP2
  have hv : v.im = 0 := by
    have h2 : (2 * (X : R) * (Y : R) * v) = ((2 * X * Y : ℤ) : R) * v := by
      push_cast; ring
    have := congrArg EisensteinInt.im hT
    rw [h2, intCast_mul_im, intCast_im'] at this
    have h2XY : 2 * X * Y ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h2XY
  -- norm bound
  have hnrm : nrm z ≤ Y ^ 2 := by
    have := congrArg nrm hq
    rw [nrm_mul, nrm_intCast] at this
    have hq0 : nrm q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact hY (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    have hq1 : 1 ≤ nrm q := by have := nrm_nonneg q; omega
    nlinarith [nrm_nonneg z]
  have h34 : 3 * z.im ^ 2 ≤ 4 * Y ^ 2 := by
    have := four_nrm z; nlinarith [sq_nonneg (2 * z.re - z.im)]
  -- divisibility of the `ω`-coordinate by `4Y²`
  have hdiv : z.im = 4 * Y ^ 2 * w.im := by
    have h4 : (4 * (Y : R) ^ 2 * w) = ((4 * Y ^ 2 : ℤ) : R) * w := by push_cast; ring
    have := congrArg EisensteinInt.im hw
    rw [h4, intCast_mul_im, sub_im, hv, sub_zero] at this
    exact this
  rw [hdiv] at h34 ⊢
  have hY1 : 1 ≤ Y ^ 2 := by
    have : 0 < Y ^ 2 := by positivity
    omega
  by_contra hne
  have hk : w.im ≠ 0 := by
    intro h0; apply hne; rw [h0, mul_zero]
  have hk1 : 1 ≤ w.im ^ 2 := by
    have : 0 < w.im ^ 2 := by positivity
    omega
  nlinarith [mul_le_mul hY1 hk1 (by norm_num) (by positivity)]

/-- Completeness for a nonzero integer: integer witnesses. -/
lemma complete_int {n : ℤ} (hn : n ≠ 0) :
    ∃ X Y W U V w a b c : ℤ,
      X ^ 2 - 2 * Y ^ 2 = 1 ∧
      Y * a = (2 * b - 1) * (3 * c - 1) ∧
      Y = n * W ∧
      U ^ 2 - 2 * (2 * X * Y * V) ^ 2 = 1 ∧
      n - V = 4 * Y ^ 2 * w := by
  -- first Pell solution with `n ∣ y`, `y ≠ 0`
  obtain ⟨X, W, hXW, hW⟩ :=
    Pell.exists_of_not_isSquare (d := 2 * n ^ 2) (by positivity) (not_isSquare_two_mul_sq hn)
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = n * W := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by rw [hYdef]; exact mul_ne_zero hn hW
  have hXY : X ^ 2 - 2 * Y ^ 2 = 1 := by rw [hYdef]; linear_combination hXW
  obtain ⟨a, b, c, hden⟩ := denef_int hY
  -- second Pell sequence with `A = 1 + 4Y²`, `D = 2(2XY)²`
  have hAD : (1 + 4 * Y ^ 2) ^ 2 - 2 * (2 * X * Y) ^ 2 = 1 := by
    linear_combination (-8 * Y ^ 2) * hXY
  have hU := pellSeq_norm _ _ hAD n.natAbs
  obtain ⟨-, ⟨r, hr⟩⟩ := pellSeq_cong _ _ hAD n.natAbs
  set U := (pellSeq (1 + 4 * Y ^ 2) (2 * (2 * X * Y) ^ 2) n.natAbs).1
  set V0 := (pellSeq (1 + 4 * Y ^ 2) (2 * (2 * X * Y) ^ 2) n.natAbs).2
  rcases Int.natAbs_eq n with hn' | hn'
  · refine ⟨X, Y, W, U, V0, -r, a, b, c, hXY, hden, hYdef, ?_, ?_⟩
    · linear_combination hU
    · rw [hn']; linear_combination -hr
  · refine ⟨X, Y, W, U, -V0, r, a, b, c, hXY, hden, hYdef, ?_, ?_⟩
    · linear_combination hU
    · rw [hn']; linear_combination hr

/-- **Proposition 6.3 (3).** The positive-existential formula `IsRationalIntPE`
defines exactly `ℤ ⊂ ℤ[ζ₃]`. -/
theorem isRationalIntPE_iff (z : EisensteinInt) :
    IsRationalIntPE z ↔ ∃ n : ℤ, z = (n : EisensteinInt) := by
  constructor
  · rintro (rfl | ⟨x, y, q, u, v, w, a, b, c, h1, h2, h3, h4, h5⟩)
    · exact ⟨0, by ext <;> rfl⟩
    · exact (exists_intCast_iff z).2 (sound h1 h2 h3 h4 h5)
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · left; subst hn; ext <;> rfl
    · right
      obtain ⟨X, Y, W, U, V, w, a, b, c, h1, h2, h3, h4, h5⟩ := complete_int hn
      refine ⟨X, Y, W, U, V, w, a, b, c, ?_, ?_, ?_, ?_, ?_⟩
      · have := congrArg (Int.cast : ℤ → R) h1; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h2; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h3; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h4; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h5; push_cast at this; exact this

end AllFieldsH10.AllFieldsCore.Sec6_ZinEisenstein



end


/-! # §7: height squeeze over number fields -/

section


set_option autoImplicit false

namespace AllFieldsH10.AllFieldsCore.Sec7_NumberFieldRecognition

open IsDedekindDomain NumberField
open scoped BigOperators NumberField

/-!
# The §7 height squeeze over number fields

All finite places below are prime ideals of the ring of integers. The absolute
Weil height is the height of Mathlib's system of absolute values, normalized
by the field degree. The height squeeze works over an arbitrary number field.
-/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The usual additive order, with the convention `ord w 0 = 0` used in the manuscript
formalization. Use the underlying multiplicative valuation for local integrality at zero. -/
noncomputable def ord (w : HeightOneSpectrum (𝓞 K)) (y : K) : ℤ :=
  if hy : y = 0 then 0
  else -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hy)))

@[simp] theorem ord_zero (w : HeightOneSpectrum (𝓞 K)) : ord w (0 : K) = 0 := by
  simp [ord]

theorem valuation_eq_of_ne_zero (w : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    w.valuation K y = WithZero.exp (-ord w y) := by
  rw [ord, dite_eq_right hy, neg_neg]
  exact (WithZero.coe_unzero _).symm

/-- The finite-place contribution of a zero of `y` is visible in the height of `y⁻¹`. -/
theorem log_finitePlace_inv (w : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    Real.log (FinitePlace.mk w y⁻¹) = (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) := by
  rw [map_inv₀, Real.log_inv, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _
      ((w.valuation K).ne_zero_iff.mpr hy), NNReal.coe_zpow, Real.log_zpow, ord, dite_eq_right hy,
    Int.cast_neg, neg_mul]
  norm_cast

private theorem sum_finitePlace_posLog_le (S : Finset (FinitePlace K)) (y : K) (hy : y ≠ 0) :
    ∑ w ∈ S, Real.posLog (w y) ≤ Height.logHeight₁ y := by
  classical
  let f : FinitePlace K → ℝ := fun w => Real.posLog (w y)
  have hfinite : (Function.mulSupport (fun w : FinitePlace K => w y)).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  let B := S ∪ hfinite.toFinset
  have hsupport : Function.support f ⊆ (B : Set (FinitePlace K)) := by
    intro w hw
    apply Finset.mem_union_right
    rw [Set.Finite.mem_toFinset]
    intro hw'
    exact hw (by change Real.posLog (w y) = 0; simp [hw'])
  have hle : ∑ w ∈ S, f w ≤ ∑ᶠ w, f w := by
    rw [finsum_eq_sum_of_support_subset f hsupport]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg))

/-- Weighted finite-place lower bound for the unnormalized logarithmic height.
This is the §7 product-formula argument with arbitrary finite sets of places. -/
theorem finite_order_sum_le_logHeight (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K}
    (hy : y ≠ 0) :
    ∑ w ∈ S, (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) ≤ Height.logHeight₁ y := by
  let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm.toEmbedding
  rw [← Height.logHeight₁_inv y]
  calc
    _ = ∑ w ∈ S, Real.log (FinitePlace.mk w y⁻¹) :=
      Finset.sum_congr rfl (fun w _ => (log_finitePlace_inv w hy).symm)
    _ ≤ ∑ w ∈ S, Real.posLog (FinitePlace.mk w y⁻¹) :=
      Finset.sum_le_sum (fun _ _ => by rw [Real.posLog_apply]; exact le_max_right _ _)
    _ = ∑ w ∈ S.map e, Real.posLog (w y⁻¹) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ Height.logHeight₁ y⁻¹ := sum_finitePlace_posLog_le _ _ (inv_ne_zero hy)

/-- At a completely split fibre, every residue norm is `p₀` and there are `[K:ℚ]`
places. Their common order bound therefore loses no factor of the degree. -/
theorem split_fibre_order_le_height (S : Finset (HeightOneSpectrum (𝓞 K))) (p depth : ℕ)
    (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p)
    (hp : 1 ≤ p) {y : K} (hy : y ≠ 0) (hDepth : ∀ w ∈ S, (depth : ℤ) ≤ ord w y) :
    (depth : ℝ) * Real.log (p : ℝ) ≤ weilHeight K y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [weilHeight, le_div_iff₀ hd, mul_comm (_ * _)]
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  calc
    _ = ∑ _w ∈ S, (depth : ℝ) * Real.log (p : ℝ) := by simp [hS]
    _ ≤ ∑ w ∈ S, (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      rw [hNorm w hw]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDepth w hw) hlog
    _ ≤ _ := finite_order_sum_le_logHeight S hy

theorem weilHeight_sub_le (x y : K) :
    weilHeight K (x - y) ≤ weilHeight K x + weilHeight K y + Real.log 2 := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [weilHeight]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ _ := h
    _ = _ := by field_simp [hd.ne']; ring

theorem weilHeight_intCast (n : ℤ) :
    weilHeight K (n : K) = Real.log ((max 1 n.natAbs : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [weilHeight, div_eq_iff hd.ne', NumberField.logHeight₁_eq]
  have hfinite (w : FinitePlace K) : Real.posLog (w (n : K)) = 0 := by
    apply (Real.posLog_eq_zero_iff _).2
    rw [abs_of_nonneg (apply_nonneg w _)]
    have hw : IsNonarchimedean (w ·) := FinitePlace.add_le w
    exact hw.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)
  have hinfinite (w : InfinitePlace K) : w (n : K) = (n.natAbs : ℝ) := by
    rw [← w.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  simp_rw [hfinite, finsum_zero, add_zero, hinfinite, Real.posLog_eq_log_max_one (Nat.cast_nonneg _),
    ← Nat.cast_one (R := ℝ), ← Nat.cast_max, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, mul_comm]

theorem weilHeight_intCast_le (n : ℤ) (H : ℕ) (hn : max 1 n.natAbs ≤ 2 ^ H) :
    weilHeight K (n : K) ≤ (H : ℝ) * Real.log 2 := by
  rw [weilHeight_intCast, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hn)

/-- At the selected split fibre, sufficiently deep agreement with an integer
forces equality under the manuscript's two global height bounds. The order
hypothesis is used only for a nonzero difference. -/
theorem eq_integer_of_split_fibre (S : Finset (HeightOneSpectrum (𝓞 K))) (p t H : ℕ)
    (C : ℝ) (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p)
    (hp : 1 ≤ p) (hH : 1 ≤ H) (ht : C + 2 * Real.log 2 < (t : ℝ) * Real.log (p : ℝ))
    (x : K) (n : ℤ) (hx : weilHeight K x ≤ C * H)
    (hn : max 1 n.natAbs ≤ 2 ^ H)
    (hDepth : x ≠ (n : K) → ∀ w ∈ S, ((t * H : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) := by
  by_contra hne
  have hl := split_fibre_order_le_height S p (t * H) hS hNorm hp
    (sub_ne_zero.mpr hne) (hDepth hne)
  have hu := weilHeight_sub_le x (n : K)
  have hi := weilHeight_intCast_le (K := K) n H hn
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hstrict := mul_lt_mul_of_pos_right ht (lt_of_lt_of_le zero_lt_one hHr)
  have hlog := mul_le_mul_of_nonneg_left hHr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  push_cast at hl
  linarith [show ((t : ℝ) * H) * Real.log (p : ℝ) = ((t : ℝ) * Real.log (p : ℝ)) * H by ring]

end NumberField

end AllFieldsH10.AllFieldsCore.Sec7_NumberFieldRecognition


end


/-! # §7.1: numerator-ideal norm -/

section


set_option autoImplicit false

/-!
# §7.1 Numerator-ideal norm `A(P')` and the one-input height bound

This file formalizes, purely in Mathlib and over genuine number fields, the
arithmetic of `totally-real-h10.tex` §7.1 (and the height squeeze of §7.2).

* For `α : F` in a number field `F` we define the genuine numerator ideal
  `numIdeal α = ∏_{𝔓 : v_𝔓(α) > 0} 𝔓 ^ v_𝔓(α)` over `HeightOneSpectrum (𝓞 F)`
  and its absolute norm `numeratorIdealNorm α = A(α) = N(numIdeal α)`.
* A place with positive valuation contributes to `A(α)` no matter what
  happens at other places (no cancellation between zeros and poles).
* Distinct rational primes each lying below some zero of `α` have product
  `≤ A(α)`; consequently the split-place product
  `M = ∏_{w ∈ T} N(w) ≤ ∏_ℓ ℓ^d ≤ A(α)^d`, `d = [K:ℚ]`.
* Two tube bounds at `ξ` and `ξ + x` give `h(x) ≤ (2 C_H + log 2) A^{d₁}`.
* The split-prime height squeeze at `p₀` then forces `x = n`.

The valuation `ord` and the height lemmas are reused from
`AllFieldsH10.AllFieldsCore.Sec7_NumberFieldRecognition`.
-/

namespace AllFieldsH10.AllFieldsCore.Sec7_NumeratorIdealNorm

open IsDedekindDomain NumberField
open scoped BigOperators NumberField
open AllFieldsH10.AllFieldsCore.Sec7_NumberFieldRecognition

section Basic

variable {F : Type*} [Field F] [NumberField F]

/-- Every finite place has residue norm at least `2`. -/
theorem one_lt_absNorm (v : HeightOneSpectrum (𝓞 F)) : 1 < v.asIdeal.absNorm := by
  have h0 : v.asIdeal.absNorm ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

/-- Only finitely many places see a zero of `α`. -/
theorem numSupportSet_finite (α : F) :
    {v : HeightOneSpectrum (𝓞 F) | 0 < ord v α}.Finite := by
  by_cases hα : α = 0
  · subst hα; simp
  have hfin : (Function.mulSupport fun w : FinitePlace F => w α⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hα)
  refine (hfin.image FinitePlace.equivHeightOneSpectrum).subset ?_
  intro v hv
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
  change FinitePlace.mk v α⁻¹ ≠ 1
  intro h1
  have hlog := log_finitePlace_inv v hα
  rw [h1, Real.log_one] at hlog
  have hN : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast one_lt_absNorm v
  have hv' : (0 : ℝ) < ord v α := by exact_mod_cast hv
  have := mul_pos hv' (Real.log_pos hN)
  linarith

/-- The finite set of places where `α` has a zero. -/
noncomputable def numSupport (α : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (numSupportSet_finite α).toFinset

theorem mem_numSupport {α : F} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ numSupport α ↔ 0 < ord v α := by
  simp [numSupport]

/-- The genuine numerator ideal `𝔑 = ∏_{v(α) > 0} 𝔓_v ^ v(α)` of `α`. -/
noncomputable def numIdeal (α : F) : Ideal (𝓞 F) :=
  ∏ v ∈ numSupport α, v.asIdeal ^ (ord v α).toNat

/-- The numerator-ideal norm `A(α) = N_{F/ℚ}(𝔑)`. -/
noncomputable def numeratorIdealNorm (α : F) : ℕ :=
  Ideal.absNorm (numIdeal α)

theorem numeratorIdealNorm_eq_prod (α : F) :
    numeratorIdealNorm α =
      ∏ v ∈ numSupport α, v.asIdeal.absNorm ^ (ord v α).toNat := by
  simp [numeratorIdealNorm, numIdeal, map_prod, map_pow]

theorem one_le_numeratorIdealNorm (α : F) : 1 ≤ numeratorIdealNorm α := by
  rw [numeratorIdealNorm_eq_prod]
  exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ =>
    pow_ne_zero _ (by have := one_lt_absNorm v; omega))

theorem pow_dvd_numIdeal {α : F} {v : HeightOneSpectrum (𝓞 F)} (hv : 0 < ord v α) :
    v.asIdeal ^ (ord v α).toNat ∣ numIdeal α :=
  Finset.dvd_prod_of_mem _ (mem_numSupport.2 hv)

/-- **No cancellation.** A place `v` with `v(α) > 0` divides the numerator
ideal, and its norm (which is `> 1`) — indeed its full power `N(v)^{v(α)}` —
divides `A(α)`.  This holds whatever the valuations of `α` at all other
places (in particular regardless of any poles of `α` elsewhere). -/
theorem numeratorExponent_pos_despite_denominator {α : F} {v : HeightOneSpectrum (𝓞 F)}
    (hv : 0 < ord v α) :
    v ∈ numSupport α ∧ v.asIdeal ∣ numIdeal α ∧
      v.asIdeal.absNorm ^ (ord v α).toNat ∣ numeratorIdealNorm α ∧
      v.asIdeal.absNorm ∣ numeratorIdealNorm α ∧ 1 < v.asIdeal.absNorm := by
  have hpos : (ord v α).toNat ≠ 0 := by omega
  have hpow := pow_dvd_numIdeal hv
  have hpowN : v.asIdeal.absNorm ^ (ord v α).toNat ∣ numeratorIdealNorm α := by
    have := map_dvd Ideal.absNorm hpow
    rwa [map_pow] at this
  exact ⟨mem_numSupport.2 hv, (dvd_pow_self _ hpos).trans hpow, hpowN,
    (dvd_pow_self _ hpos).trans hpowN, one_lt_absNorm v⟩

/-- Same statement, with an explicit denominator place `w` (a pole of `α`)
present: the pole does not cancel the contribution of `v`. -/
theorem numerator_contribution_with_pole {α : F} {v w : HeightOneSpectrum (𝓞 F)}
    (hv : 0 < ord v α) (_hw : ord w α < 0) :
    1 < v.asIdeal.absNorm ∧ v.asIdeal.absNorm ∣ numeratorIdealNorm α :=
  ⟨one_lt_absNorm v, (numeratorExponent_pos_despite_denominator hv).2.2.2.1⟩

/-- The norm of a place above `p` divides `p ^ [F:ℚ]`. -/
theorem absNorm_dvd_prime_pow {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
    (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.absNorm ∣ p ^ Module.finrank ℚ F := by
  have := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hp)
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this

/-- A place above the rational prime `p` has norm a positive power of `p`. -/
theorem absNorm_eq_prime_pow {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ v.asIdeal.absNorm = p ^ f := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (absNorm_dvd_prime_pow hpv)
  have h1 := one_lt_absNorm v
  refine ⟨k, ?_, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [hk] at h1; simp at h1
  · exact h

theorem prime_dvd_absNorm {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ∣ v.asIdeal.absNorm := by
  obtain ⟨f, hf, he⟩ := absNorm_eq_prime_pow hp hpv
  rw [he]; exact dvd_pow_self p (by omega)

theorem prime_le_absNorm {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ≤ v.asIdeal.absNorm :=
  Nat.le_of_dvd (by have := one_lt_absNorm v; omega) (prime_dvd_absNorm hp hpv)

/-- A finite place lies above at most one rational prime. -/
theorem prime_eq_of_mem {v : HeightOneSpectrum (𝓞 F)} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) (hqv : (q : 𝓞 F) ∈ v.asIdeal) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime (p ^ Module.finrank ℚ F) (q ^ Module.finrank ℚ F) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hne)
  have hd := Nat.dvd_gcd (absNorm_dvd_prime_pow hpv) (absNorm_dvd_prime_pow hqv)
  rw [hcop, Nat.dvd_one] at hd
  have := one_lt_absNorm v
  omega

/-- **Rational-prime base bound.** If each prime `p ∈ L` lies below some zero
of `α`, then `∏_{p ∈ L} p ≤ A(α)`. -/
theorem rationalPrimeBase_le_numeratorIdealNorm (α : F) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) :
    ∏ p ∈ L, p ≤ numeratorIdealNorm α := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · simpa using one_le_numeratorIdealNorm α
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hcontact p₁ hp₁).choose⟩
  choose! g hg using hcontact
  have hinj : ∀ p ∈ L, ∀ q ∈ L, g p = g q → p = q := by
    intro p hp q hq hpq
    have hp' := (hg p hp).1
    rw [hpq] at hp'
    exact prime_eq_of_mem (hL p hp) (hL q hq) hp' (hg q hq).1
  rw [numeratorIdealNorm_eq_prod]
  calc
    ∏ p ∈ L, p ≤ ∏ p ∈ L, (g p).asIdeal.absNorm ^ (ord (g p) α).toNat := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hpos : (ord (g p) α).toNat ≠ 0 := by have := (hg p hp).2; omega
      exact (prime_le_absNorm (hL p hp) (hg p hp).1).trans (Nat.le_self_pow hpos _)
    _ = ∏ v ∈ L.image g, v.asIdeal.absNorm ^ (ord v α).toNat :=
      (Finset.prod_image (f := fun v => v.asIdeal.absNorm ^ (ord v α).toNat) hinj).symm
    _ ≤ ∏ v ∈ numSupport α, v.asIdeal.absNorm ^ (ord v α).toNat := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro v hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
        exact mem_numSupport.2 (hg p hp).2
      · intro v _ _
        exact Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by have := one_lt_absNorm v; omega))

/-- `(∏_{p ∈ L} p)^d ≤ A(α)^d`. -/
theorem rationalPrimeProduct_le_numeratorIdealNorm_pow (α : F) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) (d : ℕ) :
    (∏ p ∈ L, p) ^ d ≤ numeratorIdealNorm α ^ d :=
  Nat.pow_le_pow_left (rationalPrimeBase_le_numeratorIdealNorm α L hL hcontact) d

end Basic

section SplitProduct

variable {K : Type*} [Field K] [NumberField K]

/-- The places of `K` above a fixed rational prime `p` have product of norms
dividing `p ^ [K:ℚ]`. -/
theorem prod_absNorm_dvd_prime_pow (T : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ)
    (hT : ∀ w ∈ T, (p : 𝓞 K) ∈ w.asIdeal) :
    ∏ w ∈ T, w.asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := by
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ fun w hw => Ideal.dvd_span_singleton.2 (hT w hw)
    intro v _ w _ hvw
    have := v.isMaximal
    have := w.isMaximal
    exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
  have := map_dvd Ideal.absNorm hdvd
  rwa [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this

/-- **`M ≤ ∏_ℓ ℓ^d`.** A finite set `T` of places of `K`, each above a prime of `L`,
has `∏_{w ∈ T} N(w) ≤ (∏_{ℓ ∈ L} ℓ)^{[K:ℚ]}`. -/
theorem prod_absNorm_le_rationalPrimeProduct (T : Finset (HeightOneSpectrum (𝓞 K)))
    (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
    (hT : ∀ w ∈ T, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) :
    ∏ w ∈ T, w.asIdeal.absNorm ≤ (∏ p ∈ L, p) ^ Module.finrank ℚ K := by
  classical
  choose! f hfL hf using hT
  rw [← Finset.prod_fiberwise_of_maps_to hfL, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp => ?_
  refine Nat.le_of_dvd (pow_pos (hL p hp).pos _) (prod_absNorm_dvd_prime_pow _ p ?_)
  intro w hw
  obtain ⟨hwT, rfl⟩ := Finset.mem_filter.1 hw
  exact hf w hwT

/-- **`M(ξ) ≤ A(P')^d`.** If every counted place `w ∈ T` of `K` lies above a
prime `ℓ ∈ L`, and every `ℓ ∈ L` lies below a zero of `α ∈ F` (`F` any number
field, e.g. `F ⊇ K`), then `∏_{w ∈ T} N(w) ≤ A(α)^{[K:ℚ]}`. -/
theorem splitProduct_le_numeratorIdealNorm_pow {F : Type*} [Field F] [NumberField F]
    (α : F) (T : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT : ∀ w ∈ T, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) :
    ∏ w ∈ T, w.asIdeal.absNorm ≤ numeratorIdealNorm α ^ Module.finrank ℚ K :=
  (prod_absNorm_le_rationalPrimeProduct T L hL hT).trans
    (rationalPrimeProduct_le_numeratorIdealNorm_pow α L hL hcontact _)

end SplitProduct

section Height

variable {K : Type*} [Field K] [NumberField K]

/-- Exponent comparison `M^κ ≤ (A^d)^κ = A^{dκ} ≤ A^{d₁}`. -/
theorem exponent_comparison (M : ℝ) (A d d1 : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (hA : 1 ≤ A)
    (hM0 : 0 ≤ M) (hM : M ≤ (A : ℝ) ^ d) (hExp : (d : ℝ) * κ ≤ d1) :
    M ^ κ ≤ ((A ^ d1 : ℕ) : ℝ) := by
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  calc
    M ^ κ ≤ ((A : ℝ) ^ d) ^ κ := Real.rpow_le_rpow hM0 hM hκ
    _ = (A : ℝ) ^ ((d : ℝ) * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ (A : ℝ) ^ (d1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hExp
    _ = ((A ^ d1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- **Height pullback at two shifts.** From the tube bounds
`h(ξ) ≤ C_H M₀^κ`, `h(ξ+x) ≤ C_H M₁^κ` with `M₀, M₁ ≤ A^d` and `dκ ≤ d₁`,
the genuine Weil-height triangle inequality gives
`h(x) ≤ (2 C_H + log 2) · A^{d₁}`. -/
theorem height_pullback_two_shifts (x ξ : K) (M0 M1 : ℝ) (A d d1 : ℕ) (κ C_H : ℝ)
    (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H) (hA : 1 ≤ A) (hExp : (d : ℝ) * κ ≤ d1)
    (hM0n : 0 ≤ M0) (hM1n : 0 ≤ M1)
    (hM0 : M0 ≤ (A : ℝ) ^ d) (hM1 : M1 ≤ (A : ℝ) ^ d)
    (hξ : weilHeight K ξ ≤ C_H * M0 ^ κ)
    (hξx : weilHeight K (ξ + x) ≤ C_H * M1 ^ κ) :
    weilHeight K x ≤ (2 * C_H + Real.log 2) * ((A ^ d1 : ℕ) : ℝ) := by
  have hH : (1 : ℝ) ≤ ((A ^ d1 : ℕ) : ℝ) := by
    have : 1 ≤ A ^ d1 := Nat.one_le_pow _ _ hA
    exact_mod_cast this
  have e0 := mul_le_mul_of_nonneg_left (exponent_comparison M0 A d d1 κ hκ hA hM0n hM0 hExp) hCH
  have e1 := mul_le_mul_of_nonneg_left (exponent_comparison M1 A d d1 κ hκ hA hM1n hM1 hExp) hCH
  have htri := weilHeight_sub_le (ξ + x) ξ
  rw [add_sub_cancel_left] at htri
  have hlog := mul_le_mul_of_nonneg_left hH (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  nlinarith

/-- The genuine two-shift height bound with `A = A(α)` the numerator-ideal norm
and `M(ξ), M(ξ+x)` the norm products over the counted places `T₀, T₁`. -/
theorem height_pullback_numeratorIdealNorm {F : Type*} [Field F] [NumberField F]
    (α : F) (x ξ : K) (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT0 : ∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hT1 : ∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α)
    (d1 : ℕ) (κ C_H : ℝ) (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H)
    (hExp : (Module.finrank ℚ K : ℝ) * κ ≤ d1)
    (hξ : weilHeight K ξ ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (hξx : weilHeight K (ξ + x) ≤
      C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ) :
    weilHeight K x ≤
      (2 * C_H + Real.log 2) * ((numeratorIdealNorm α ^ d1 : ℕ) : ℝ) := by
  have h0 := splitProduct_le_numeratorIdealNorm_pow α T0 L hL hT0 hcontact
  have h1 := splitProduct_le_numeratorIdealNorm_pow α T1 L hL hT1 hcontact
  refine height_pullback_two_shifts x ξ _ _ (numeratorIdealNorm α) (Module.finrank ℚ K) d1 κ C_H
    hκ hCH (one_le_numeratorIdealNorm α) hExp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ?_ ?_ hξ hξx
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- **Split-prime height squeeze.** If `h(x) ≤ C₂ H`, `max(1,|n|) ≤ 2^H`, and
`v_w(x - n) ≥ t₀ H` at all `[K:ℚ]` degree-one places `w | p₀`, with
`t₀ log p₀ > C₂ + 2 log 2`, then `x = n`. -/
theorem split_prime_height_squeeze (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 H : ℕ)
    (C2 : ℝ) (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p0)
    (hp0 : 1 ≤ p0) (hH : 1 ≤ H) (ht0 : C2 + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ))
    (x : K) (n : ℤ) (hx : weilHeight K x ≤ C2 * H)
    (hn : max 1 n.natAbs ≤ 2 ^ H)
    (hDepth : x ≠ (n : K) → ∀ w ∈ S, ((t0 * H : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) :=
  eq_integer_of_split_fibre S p0 t0 H C2 hS hNorm hp0 hH ht0 x n hx hn hDepth

/-- **§7.1 + §7.2 assembled.** The two one-input tests for the same `α = ρ_E(P')`
at `ξ₀` and `ξ₀ + x`, the size condition `max(1,|n|) ≤ 2^H` with
`H = A(α)^{d₁}`, and depth `t₀ H` agreement with `n` at the split fibre above
`p₀` force `x = n`. -/
theorem native_integer_of_numeratorIdealNorm {F : Type*} [Field F] [NumberField F]
    (α : F) (x ξ0 : K) (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT0 : ∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hT1 : ∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α)
    (d1 : ℕ) (κ C_H : ℝ) (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H)
    (hExp : (Module.finrank ℚ K : ℝ) * κ ≤ d1)
    (hξ : weilHeight K ξ0 ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (hξx : weilHeight K (ξ0 + x) ≤
      C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 : ℕ)
    (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p0)
    (hp0 : 1 ≤ p0)
    (ht0 : (2 * C_H + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ))
    (n : ℤ) (hn : max 1 n.natAbs ≤ 2 ^ (numeratorIdealNorm α ^ d1))
    (hDepth : x ≠ (n : K) → ∀ w ∈ S,
      ((t0 * numeratorIdealNorm α ^ d1 : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) := by
  have hx := height_pullback_numeratorIdealNorm α x ξ0 T0 T1 L hL hT0 hT1 hcontact d1 κ C_H
    hκ hCH hExp hξ hξx
  exact split_prime_height_squeeze S p0 t0 (numeratorIdealNorm α ^ d1) (2 * C_H + Real.log 2)
    hS hNorm hp0 (Nat.one_le_pow _ _ (one_le_numeratorIdealNorm α)) ht0 x n hx hn hDepth

end Height

end AllFieldsH10.AllFieldsCore.Sec7_NumeratorIdealNorm



end


/-! # §6–§7 integration: interpretation of `ℤ`, DPRM pullback, recognition -/

section

set_option linter.unusedSectionVars false

namespace AllFieldsH10.AllFieldsCore.Wave3_SquaringAndRecognition

open AllFieldsH10.AllFieldsCore AllFieldsH10.AllFieldsCore.FieldCoordinateEquations
open AllFieldsH10.AllFieldsCore.Sec6_EllipticDiophantine

/-! ## 1. The Pell formula is the positive-existential definition of `ℤ ⊂ ℤ[ζ₃]` -/

/-- `Sec6_EllipticDiophantine.PellFormula` is literally `Sec6_ZinEisenstein.IsRationalIntPE`;
Proposition 6.3 therefore discharges the hypothesis `hZ`. -/
theorem pellFormula_iff (z : EisensteinInt) : PellFormula z ↔ ∃ n : ℤ, z = n :=
  Sec6_ZinEisenstein.isRationalIntPE_iff z


section MarkedCarrierAllK

variable {K : Type} [Field K] (E : MarkedCarrierAllK K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K E.F)

/-- A CM basis `P, Q = [ζ₃]P` of `Λ = [3]E_B(F)`: the data that `ConcreteCMRankOneAllK` provides. -/
def CMBasisAllK (P Q : E.points) : Prop :=
  P ≠ 0 ∧ Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ∧
    ∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S

theorem exists_cmBasis (hE : ConcreteCMRankOneAllK E) : ∃ P Q : E.points, CMBasisAllK E P Q := by
  obtain ⟨P, Q, hP, hinj, hΛ, -⟩ := hE
  exact ⟨P, Q, hP, hinj, hΛ⟩

/-- A relation `Sq` on points is a `K`-Diophantine squaring relation on `Λ` (Theorem 6.2's
conclusion): its graph is Diophantine over `K` in the coordinates `pointCodingK`, and on
`Λ ≅ ℤ[ζ₃]` it is exactly the graph of `z ↦ z²`. -/
def IsDiophSquaringAllK (P Q : E.points) (Sq : E.points → E.points → Prop) : Prop :=
  (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)) ∧
    ∀ z w : EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2

/-- **Interpretation of `(ℤ, +, ·)` over `K`, unconditional in the Pell step.** For a CM
basis `P, Q` and any `K`-Diophantine squaring relation on `Λ`, the set `ℤ · P` and the graphs of
`+` and `·` on it are Diophantine over `K`. -/
theorem interpretation_Z_diophK_of_basis (P Q : E.points) (hB : CMBasisAllK E P Q)
    (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaringAllK E b P Q Sq) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) :=
  interpretation_diophK E b P Q hB.2.1 hB.2.2 Sq hSq.1 hSq.2 pellFormula_iff

/-- **Target 1: `interpretation_Z_diophK`.** From `ConcreteCMRankOneAllK E` alone there is a CM
basis `P, Q` of `Λ` such that, for *every* `K`-Diophantine squaring relation `Sq` on `Λ`, the
interpreted ring `(ℤ, +, ·)` on `ℤ · P ⊂ Λ ⊂ K^{3|ιb|}` is Diophantine over `K`. The Pell
hypothesis `hZ` of `interpretation_diophK_of_concreteCMRankOne` is discharged by
`Sec6_ZinEisenstein.isRationalIntPE_iff`. -/
theorem interpretation_Z_diophK (hE : ConcreteCMRankOneAllK E) :
    ∃ P Q : E.points, CMBasisAllK E P Q ∧
      ∀ Sq : E.points → E.points → Prop, IsDiophSquaringAllK E b P Q Sq →
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hB⟩ := exists_cmBasis E hE
  exact ⟨P, Q, hB, fun Sq hSq => interpretation_Z_diophK_of_basis E b P Q hB Sq hSq⟩

end MarkedCarrierAllK

/-! ## 2. Pulling Diophantine subsets of `ℕⁿ` back to an interpreted copy of `ℤ` -/

section Pullback

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}

/-- Finite conjunctions of coded Diophantine relations. -/
theorem dioph_forall {ι κ : Type*} [Finite ι] [Finite κ] {R : κ → (ι → α) → Prop}
    (h : ∀ j, C.Dioph (R j)) : C.Dioph (fun a => ∀ j, R j a) := by
  refine (IsDiophantineOn.and (Coding.Dioph.univ (C := C) ι) (dio_forall h)).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, hall⟩
    refine ⟨a, ha, fun j => ?_⟩
    obtain ⟨c, hc, hR⟩ := hall j
    rwa [Coding.eq_of_codes hc ha] at hR
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, fun j => ⟨a, ha, hR j⟩⟩

/-- The interpreted product on `ℤ · P`. -/
def IMul (P A B D : α) : Prop := ∃ m n : ℤ, A = m • P ∧ B = n • P ∧ D = (m * n) • P

/-- The interpreted natural numbers `ℕ · P`. -/
def INat (P A : α) : Prop := ∃ n : ℕ, A = (n : ℤ) • P

/-- An interpretation of `(ℤ, +, ·)` on `ℤ · P` that is Diophantine for the coding `C`. -/
structure IntInterp (C : Coding k α ρ) (P : α) : Prop where
  add : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)
  const : ∀ c : α, C.Dioph (fun a : Fin 1 → α => a 0 = c)
  mul : C.Dioph (fun a : Fin 3 → α => IMul P (a 0) (a 1) (a 2))
  inj : ∀ m n : ℤ, m • P = n • P → m = n

variable {P : α}

theorem IntInterp.natCast_inj (h : IntInterp C P) {m n : ℕ}
    (hmn : (m : ℤ) • P = (n : ℤ) • P) : m = n := by
  exact_mod_cast h.inj _ _ hmn

/-- **Lagrange.** `ℕ · P` is Diophantine: `A = n P` with `n ≥ 0` iff `A` is a sum of four
interpreted squares. -/
theorem natPt_dioph (h : IntInterp C P) : C.Dioph (fun a : Fin 1 → α => INat P (a 0)) := by
  have hM := h.mul
  have hA := h.add
  refine Coding.Dioph.congr (R := fun a => ∃ y1, ∃ s1, ∃ y2, ∃ s2, ∃ y3, ∃ s3, ∃ y4, ∃ s4,
      ∃ t1, ∃ t2, IMul P y1 y1 s1 ∧ IMul P y2 y2 s2 ∧ IMul P y3 y3 s3 ∧ IMul P y4 y4 s4 ∧
        t1 = s1 + s2 ∧ t2 = t1 + s3 ∧ a 0 = t2 + s4) ?_ fun a => ?_
  · repeat (first
      | exact hM.pull3 (Rel := IMul P) _ _ _
      | exact hA.add_at _ _ _
      | apply Coding.Dioph.and
      | (apply Coding.Dioph.exists_one; beta_reduce))
  · constructor
    · rintro ⟨_, _, _, _, _, _, _, _, t1, t2, ⟨m1, n1, rfl, h1, rfl⟩, ⟨m2, n2, rfl, h2, rfl⟩,
        ⟨m3, n3, rfl, h3, rfl⟩, ⟨m4, n4, rfl, h4, rfl⟩, rfl, rfl, ha⟩
      obtain rfl := h.inj _ _ h1
      obtain rfl := h.inj _ _ h2
      obtain rfl := h.inj _ _ h3
      obtain rfl := h.inj _ _ h4
      refine ⟨(m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4).toNat, ?_⟩
      rw [ha, Int.toNat_of_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _)
        (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)), add_smul, add_smul, add_smul]
    · rintro ⟨n, hn⟩
      obtain ⟨p, q, r, s, hpqrs⟩ := Nat.sum_four_squares n
      refine ⟨(p : ℤ) • P, ((p : ℤ) * p) • P, (q : ℤ) • P, ((q : ℤ) * q) • P, (r : ℤ) • P,
        ((r : ℤ) * r) • P, (s : ℤ) • P, ((s : ℤ) * s) • P, _, _, ⟨_, _, rfl, rfl, rfl⟩,
        ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
      rw [hn, ← add_smul, ← add_smul, ← add_smul, ← hpqrs]
      congr 1
      push_cast
      ring

/-- The graph of a function `f : ℕ^ι → ℤ` on the interpreted copy: the `some i` coordinates
are `x i • P` with `x i ∈ ℕ`, and the `none` coordinate is `f x • P`. -/
def PolyRep (C : Coding k α ρ) (P : α) {ι : Type*} (f : (ι → ℕ) → ℤ) : Prop :=
  C.Dioph (fun a : Option ι → α =>
    ∃ x : ι → ℕ, (∀ i, a (some i) = (x i : ℤ) • P) ∧ a none = f x • P)

theorem vars_iff {ι : Type*} (a : Option ι → α) :
    (∀ i, INat P (a (some i))) ↔ ∃ x : ι → ℕ, ∀ i, a (some i) = (x i : ℤ) • P :=
  ⟨fun hv => ⟨fun i => (hv i).choose, fun i => (hv i).choose_spec⟩,
    fun ⟨x, hx⟩ i => ⟨x i, hx i⟩⟩

theorem vars_unique (h : IntInterp C P) {ι : Type*} {a : Option ι → α} {x y : ι → ℕ}
    (hx : ∀ i, a (some i) = (x i : ℤ) • P) (hy : ∀ i, a (some i) = (y i : ℤ) • P) : x = y :=
  funext fun i => h.natCast_inj ((hx i).symm.trans (hy i))

/-- The two maps placing a sub-term's output coordinate on an auxiliary variable. -/
def auxMap {ι : Type*} (j : Fin 2) : Option ι → Option ι ⊕ Fin 2 :=
  fun o => o.elim (Sum.inr j) (fun i => Sum.inl (some i))

@[simp] theorem auxMap_none {ι : Type*} (j : Fin 2) : auxMap (ι := ι) j none = Sum.inr j := rfl
@[simp] theorem auxMap_some {ι : Type*} (j : Fin 2) (i : ι) :
    auxMap j (some i) = Sum.inl (some i) := rfl

/-- **Every `IsPoly` function has a Diophantine interpreted graph.** -/
theorem polyRep_of_isPoly (h : IntInterp C P) {ι : Type*} [Finite ι] {f : (ι → ℕ) → ℤ}
    (hf : IsPoly f) : PolyRep C P f := by
  have hN := natPt_dioph h
  have hvars : C.Dioph (fun a : Option ι → α => ∀ i, INat P (a (some i))) :=
    dioph_forall fun i => hN.pull1 (Rel := INat P) (some i)
  induction hf with
  | proj j =>
    refine (hvars.and (Coding.Dioph.eq none (some j))).congr fun a => ?_
    rw [vars_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨x, hx, he.trans (hx j)⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, he.trans (hx j).symm⟩
  | const n =>
    refine (hvars.and ((h.const (n • P)).pull1 (Rel := fun X => X = n • P) none)).congr
      fun a => ?_
    rw [vars_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨x, hx, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, he⟩
  | @sub f g _ _ ihf ihg =>
    have hR : C.Dioph (fun c : Option ι ⊕ Fin 2 → α =>
        (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 0) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 0) none = f x • P) ∧
          (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 1) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 1) none = g x • P) ∧
          c (Sum.inr 0) = c (Sum.inl none) + c (Sum.inr 1)) :=
      (ihf.pullback (auxMap 0)).and ((ihg.pullback (auxMap 1)).and (h.add.add_at _ _ _))
    refine (Coding.Dioph.exists_ hR).congr fun a => ?_
    simp only [Function.comp_apply, auxMap_none, auxMap_some, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨c, ⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩, hsum⟩
      obtain rfl := vars_unique h hx hy
      refine ⟨x, hx, ?_⟩
      rw [sub_smul, ← hfx, ← hgy, hsum, add_sub_cancel_right]
    · rintro ⟨x, hx, he⟩
      refine ⟨![f x • P, g x • P], ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he, ← add_smul, sub_add_cancel]
  | @mul f g _ _ ihf ihg =>
    have hR : C.Dioph (fun c : Option ι ⊕ Fin 2 → α =>
        (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 0) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 0) none = f x • P) ∧
          (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 1) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 1) none = g x • P) ∧
          IMul P (c (Sum.inr 0)) (c (Sum.inr 1)) (c (Sum.inl none))) :=
      (ihf.pullback (auxMap 0)).and ((ihg.pullback (auxMap 1)).and
        (h.mul.pull3 (Rel := IMul P) _ _ _))
    refine (Coding.Dioph.exists_ hR).congr fun a => ?_
    simp only [Function.comp_apply, auxMap_none, auxMap_some, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨c, ⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩, ⟨m, n, hm, hn, hmn⟩⟩
      obtain rfl := vars_unique h hx hy
      obtain rfl := h.inj _ _ (hfx.symm.trans hm)
      obtain rfl := h.inj _ _ (hgy.symm.trans hn)
      exact ⟨x, hx, hmn⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨![f x • P, g x • P], ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ⟨f x, g x, rfl, rfl, he⟩⟩

end Pullback

/-! ### From Mathlib's `Dioph` and DPRM to the interpreted integers -/

section DPRM

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}
  {P : α}

/-- An `IsPoly` function depends on finitely many variables. -/
theorem isPoly_finite_support {γ : Type*} {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ s : Finset γ, ∀ x y : γ → ℕ, (∀ i ∈ s, x i = y i) → f x = f y := by
  classical
  induction hf with
  | proj i => exact ⟨{i}, fun x y h => by simp [h i (Finset.mem_singleton_self i)]⟩
  | const n => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun x y h => by
      beta_reduce
      rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
        ht x y fun i hi => h i (Finset.mem_union_right _ hi)]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun x y h => by
      beta_reduce
      rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
        ht x y fun i hi => h i (Finset.mem_union_right _ hi)]⟩

/-- Substituting polynomial functions for the variables of an `IsPoly` function. -/
theorem isPoly_comp {γ δ : Type*} {f : (γ → ℕ) → ℤ} (hf : IsPoly f)
    (φ : (δ → ℕ) → (γ → ℕ)) (hφ : ∀ i, IsPoly fun w => (φ w i : ℤ)) :
    IsPoly (fun w => f (φ w)) := by
  induction hf with
  | proj i => exact hφ i
  | const n => exact IsPoly.const n
  | sub _ _ ihf ihg => exact ihf.sub ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

/-- **Every Diophantine subset of `ℕⁿ` (Mathlib's `Dioph`) is Diophantine on the interpreted
copy `ℕ · P`.** -/
theorem interpreted_dioph_of_dioph (h : IntInterp C P) {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : Dioph S) :
    C.Dioph (fun a : Fin n → α => ∃ v ∈ S, ∀ i, a i = (v i : ℤ) • P) := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨s, hs⟩ := isPoly_finite_support p.isPoly
  let β' := {j : β // (Sum.inr j : Fin n ⊕ β) ∈ s}
  have : Finite β' := Finite.of_injective (fun j : β' => (⟨Sum.inr j.1, j.2⟩ : s))
    (fun j j' hjj => Subtype.ext (Sum.inr_injective (congrArg Subtype.val hjj)))
  let ext0 : (β' → ℕ) → β → ℕ := fun t j =>
    if hj : (Sum.inr j : Fin n ⊕ β) ∈ s then t ⟨j, hj⟩ else 0
  let φ : (Fin n ⊕ β' → ℕ) → (Fin n ⊕ β → ℕ) := fun w =>
    Sum.elim (fun i => w (Sum.inl i)) (ext0 (fun j => w (Sum.inr j)))
  let g : (Fin n ⊕ β' → ℕ) → ℤ := fun w => p (φ w)
  have hg : IsPoly g := isPoly_comp p.isPoly φ (fun i => by
    rcases i with i | j
    · exact IsPoly.proj (Sum.inl i)
    · by_cases hj : (Sum.inr j : Fin n ⊕ β) ∈ s
      · simpa [φ, ext0, hj] using IsPoly.proj (α := Fin n ⊕ β') (Sum.inr ⟨j, hj⟩)
      · simpa [φ, ext0, hj] using IsPoly.const (α := Fin n ⊕ β') 0)
  have hSg : ∀ v, v ∈ S ↔ ∃ t : β' → ℕ, g (Sum.elim v t) = 0 := by
    intro v
    rw [hp v]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun j => t j.1, ?_⟩
      rw [← ht]
      apply hs
      intro i hi
      rcases i with i | j
      · rfl
      · simp [φ, ext0, hi]
    · rintro ⟨t, ht⟩
      exact ⟨ext0 t, ht⟩
  have hR := polyRep_of_isPoly h hg
  let mapR : Option (Fin n ⊕ β') → Fin n ⊕ (β' ⊕ Unit) := fun o =>
    o.elim (Sum.inr (Sum.inr ())) (fun i => i.elim Sum.inl (fun j => Sum.inr (Sum.inl j)))
  have hR2 : C.Dioph (fun d : Fin n ⊕ (β' ⊕ Unit) → α =>
      (∃ x : Fin n ⊕ β' → ℕ, (∀ i, (d ∘ mapR) (some i) = (x i : ℤ) • P) ∧
        (d ∘ mapR) none = g x • P) ∧ d (Sum.inr (Sum.inr ())) = 0) :=
    (hR.pullback mapR).and ((h.const 0).pull1 (Rel := fun X => X = 0) _)
  refine (Coding.Dioph.exists_ hR2).congr fun a => ?_
  constructor
  · rintro ⟨c, ⟨x, hx, hnone⟩, hzero⟩
    simp only [Function.comp_apply, mapR, Option.elim, Sum.elim_inr] at hnone hzero
    have hg0 : g x = 0 := h.inj _ _ (by rw [← hnone, hzero, zero_smul])
    refine ⟨fun i => x (Sum.inl i), (hSg _).2 ⟨fun j => x (Sum.inr j), ?_⟩, fun i => ?_⟩
    · convert hg0 using 2
      funext i
      rcases i with i | j <;> rfl
    · simpa [mapR] using hx (Sum.inl i)
  · rintro ⟨v, hv, hav⟩
    obtain ⟨t, ht⟩ := (hSg v).1 hv
    refine ⟨Sum.elim (fun j => (t j : ℤ) • P) (fun _ => 0), ⟨Sum.elim v t, fun i => ?_, ?_⟩, ?_⟩
    · rcases i with i | j
      · simp [mapR, hav i]
      · simp [mapR]
    · simp [mapR, ht]
    · simp

/-- With DPRM: every r.e. subset of `ℕⁿ` is Diophantine on `ℕ · P`. -/
theorem interpreted_dioph_of_re_nat (hD : DPRM_REDiophantine) (h : IntInterp C P)
    {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred fun v : Fin n → ℕ => v ∈ S) :
    C.Dioph (fun a : Fin n → α => ∃ v ∈ S, ∀ i, a i = (v i : ℤ) • P) :=
  interpreted_dioph_of_dioph h (hD n S hS)

/-- Decoding `ℤⁿ` from `ℕ^{n+n}` as differences `z_i = w_i - w_{n+i}`. -/
def intDecode {n : ℕ} (w : Fin (n + n) → ℕ) : Fin n → ℤ :=
  fun i => (w (Fin.castAdd n i) : ℤ) - w (Fin.natAdd n i)

/-- A subset of `ℤⁿ` is r.e. if its preimage under the difference decoding `ℕ^{n+n} → ℤⁿ` is
r.e. (the standard notion, with integers encoded as differences of natural numbers). -/
def IntREPred {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  REPred fun w : Fin (n + n) → ℕ => intDecode w ∈ S

theorem intDecode_surj {n : ℕ} (z : Fin n → ℤ) :
    intDecode (Fin.append (fun i => (z i).toNat) (fun i => (-z i).toNat)) = z := by
  funext i
  simp only [intDecode, Fin.append_left, Fin.append_right]
  omega

/-- **Target 2: `interpreted_dioph_of_re`.** With DPRM, every r.e. subset of `ℤⁿ` is
Diophantine on the interpreted copy `ℤ · P`. Integers are differences of naturals, and naturals
are sums of four interpreted squares (`natPt_dioph`). -/
theorem interpreted_dioph_of_re (hD : DPRM_REDiophantine) (h : IntInterp C P)
    {n : ℕ} {S : Set (Fin n → ℤ)} (hS : IntREPred S) :
    C.Dioph (fun a : Fin n → α => ∃ z ∈ S, ∀ i, a i = z i • P) := by
  have hT := interpreted_dioph_of_re_nat hD h (S := {w | intDecode w ∈ S}) hS
  have hsum : C.Dioph (fun d : Fin n ⊕ Fin (n + n) → α => ∀ i : Fin n,
      d (Sum.inr (Fin.castAdd n i)) = d (Sum.inl i) + d (Sum.inr (Fin.natAdd n i))) :=
    dioph_forall fun i => h.add.add_at (Sum.inl i) (Sum.inr (Fin.natAdd n i))
      (Sum.inr (Fin.castAdd n i))
  have hR : C.Dioph (fun d : Fin n ⊕ Fin (n + n) → α =>
      (∃ w ∈ {w | intDecode w ∈ S}, ∀ j, (d ∘ Sum.inr) j = (w j : ℤ) • P) ∧
        ∀ i : Fin n,
          d (Sum.inr (Fin.castAdd n i)) = d (Sum.inl i) + d (Sum.inr (Fin.natAdd n i))) :=
    (hT.pullback Sum.inr).and hsum
  refine (Coding.Dioph.exists_ hR).congr fun a => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, ⟨w, hw, hc⟩, hs⟩
    refine ⟨intDecode w, hw, fun i => ?_⟩
    rw [intDecode, sub_smul, ← hc, ← hc, hs, add_sub_cancel_right]
  · rintro ⟨z, hz, haz⟩
    refine ⟨fun j => ((Fin.append (fun i => (z i).toNat) (fun i => (-z i).toNat) j : ℕ) : ℤ) • P,
      ⟨_, by rw [intDecode_surj]; exact hz, fun j => rfl⟩, fun i => ?_⟩
    simp only [Fin.append_left, Fin.append_right, haz i, ← add_smul]
    congr 1
    omega

end DPRM

/-! ## 4. Theorem 7.1: the Diophantine native-integer predicate `Nat_K` -/

section Recognition

open IsDedekindDomain NumberField

/-- The data of `Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm` certifying
`x = n`: the two one-input tests for `α = ρ_E(P')` at `ξ₀` and `ξ₀ + x`, the size bound
`max(1, |n|) ≤ 2^H` with `H = A(α)^{d₁}`, and depth-`t₀H` agreement with `n` at the split fibre
above `p₀`. -/
def NumeratorNormCertificate {K : Type*} [Field K] [NumberField K] (x : K) (n : ℤ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : F) (ξ0 : K)
    (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ) (d1 : ℕ) (κ C_H : ℝ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 : ℕ),
    (∀ p ∈ L, p.Prime) ∧
    (∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
    (∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
    (∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < Sec7_NumberFieldRecognition.ord v α) ∧
    0 ≤ κ ∧ 0 ≤ C_H ∧ (Module.finrank ℚ K : ℝ) * κ ≤ d1 ∧
    weilHeight K ξ0 ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ ∧
    weilHeight K (ξ0 + x) ≤ C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ ∧
    S.card = Module.finrank ℚ K ∧ (∀ w ∈ S, w.asIdeal.absNorm = p0) ∧ 1 ≤ p0 ∧
    (2 * C_H + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ) ∧
    max 1 n.natAbs ≤ 2 ^ (Sec7_NumeratorIdealNorm.numeratorIdealNorm α ^ d1) ∧
    (x ≠ (n : K) → ∀ w ∈ S,
      ((t0 * Sec7_NumeratorIdealNorm.numeratorIdealNorm α ^ d1 : ℕ) : ℤ) ≤
        Sec7_NumberFieldRecognition.ord w (x - n))

/-- **Soundness of `Nat_K`** (§7.1 + §7.2), by
`Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm`. -/
theorem eq_of_numeratorNormCertificate {K : Type*} [Field K] [NumberField K] {x : K} {n : ℤ}
    (h : NumeratorNormCertificate x n) : x = (n : K) := by
  obtain ⟨F, _, _, α, ξ0, T0, T1, L, d1, κ, C_H, S, p0, t0, hL, hT0, hT1, hcontact, hκ, hCH,
    hExp, hξ, hξx, hS, hNorm, hp0, ht0, hn, hDepth⟩ := h
  exact Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm α x ξ0 T0 T1 L hL hT0 hT1
    hcontact d1 κ C_H hκ hCH hExp hξ hξx S p0 t0 hS hNorm hp0 ht0 n hn hDepth

variable {K : Type} [Field K] [NumberField K] (E : MarkedCarrierAllK K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K E.F)

/-- **The §7 recognition premise.** `Loc x A` is the local part of `Nat_K(x)` on finitely many
curve points `A` (the points `P', W, W' ∈ Λ`, membership of the relevant field elements in the
semilocal ring at `p₀` via Daans, the two one-input tests). It is Diophantine over `K` jointly in
`x` and the `pointCodingK` coordinates of `A`. Six of the points carry the integers of the
r.e. 6-index relation `Rel`. Soundness only has to produce a numerator-norm certificate, which
`eq_of_numeratorNormCertificate` turns into `x = n`. Completeness at every integer is assumed
here; in the manuscript it uses the formal group (`X.classical.formalLog`). -/
structure RecognitionPremiseAllK (P : E.points) where
  ι : Type
  [fintype : Fintype ι]
  Loc : K → (ι → E.points) → Prop
  loc_dioph : IsDiophantineOn (fun v : Unit ⊕ (ι × (Fin 3 × ιb)) → K =>
    ∃ A : ι → E.points, (∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) ∧
      Loc (v (Sum.inl ())) A)
  idx : Fin 6 → ι
  Rel : Set (Fin 6 → ℤ)
  rel_re : IntREPred Rel
  sound : ∀ (x : K) (A : ι → E.points) (m : Fin 6 → ℤ), Loc x A →
    (∀ j, A (idx j) = m j • P) → m ∈ Rel → ∃ n : ℤ, NumeratorNormCertificate x n
  complete : ∀ n : ℤ, ∃ (A : ι → E.points) (m : Fin 6 → ℤ),
    Loc (n : K) A ∧ (∀ j, A (idx j) = m j • P) ∧ m ∈ Rel

attribute [instance] RecognitionPremiseAllK.fintype

variable {E b}

/-- The native-integer predicate `Nat_K(x)`. -/
def RecognitionPremiseAllK.NatK {P : E.points} (R : RecognitionPremiseAllK E b P) (x : K) :
    Prop :=
  ∃ A : R.ι → E.points, R.Loc x A ∧ ∃ m ∈ R.Rel, ∀ j, A (R.idx j) = m j • P

theorem RecognitionPremiseAllK.natK_iff {P : E.points} (R : RecognitionPremiseAllK E b P)
    (x : K) : R.NatK x ↔ ∃ n : ℤ, x = n := by
  constructor
  · rintro ⟨A, hL, m, hm, hA⟩
    obtain ⟨n, hn⟩ := R.sound x A m hL hA hm
    exact ⟨n, eq_of_numeratorNormCertificate hn⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨A, m, hL, hA, hm⟩ := R.complete n
    exact ⟨A, hL, m, hm, hA⟩

/-- A Diophantine predicate in one coordinate gives an `IsDiophantine` predicate. -/
theorem isDiophantine_of_unit {F : Type} [Field F] {Q : F → Prop}
    (h : IsDiophantineOn (fun v : Unit → F => Q (v ()))) : IsDiophantine Q := by
  obtain ⟨m, k, sys, hs⟩ := h
  refine ⟨m, k, fun i =>
    MvPolynomial.rename (Sum.elim (fun _ : Unit => (0 : Fin (m + 1))) Fin.succ) (sys i),
    fun x => (hs (fun _ => x)).trans ?_⟩
  have hc (y : Fin m → F) : (Fin.cons x y : Fin (m + 1) → F) ∘
      Sum.elim (fun _ : Unit => (0 : Fin (m + 1))) Fin.succ = Sum.elim (fun _ : Unit => x) y := by
    funext i
    rcases i with i | i <;> simp
  simp only [MvPolynomial.eval_rename, hc]

/-- **`Nat_K` is Diophantine over `K`.** -/
theorem natK_isDiophantine (hD : DPRM_REDiophantine) {P : E.points}
    (hI : IntInterp (pointCodingK E b) P) (R : RecognitionPremiseAllK E b P) :
    IsDiophantine R.NatK := by
  have hRel : (pointCodingK E b).Dioph
      (fun a : R.ι → E.points => ∃ m ∈ R.Rel, ∀ j, (a ∘ R.idx) j = m j • P) :=
    (interpreted_dioph_of_re hD hI R.rel_re).pullback R.idx
  have hJoint : IsDiophantineOn (fun v : Unit ⊕ (R.ι × (Fin 3 × ιb)) → K =>
      ∃ A : R.ι → E.points, (∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) ∧
        R.Loc (v (Sum.inl ())) A ∧ ∃ m ∈ R.Rel, ∀ j, A (R.idx j) = m j • P) := by
    refine (R.loc_dioph.and (hRel.reindex Sum.inr)).congr fun v => ?_
    constructor
    · rintro ⟨⟨A, hA, hL⟩, ⟨A', hA', hR⟩⟩
      obtain rfl := Coding.eq_of_codes (C := pointCodingK E b) hA' hA
      exact ⟨A', hA, hL, hR⟩
    · rintro ⟨A, hA, hL, hR⟩
      exact ⟨⟨A, hA, hL⟩, ⟨A, hA, hR⟩⟩
  refine isDiophantine_of_unit ((IsDiophantineOn.exists_tuple hJoint).congr fun x => ?_)
  constructor
  · rintro ⟨y, A, -, hL, hR⟩
    exact ⟨A, hL, hR⟩
  · rintro ⟨A, hL, hR⟩
    exact ⟨fun p => (pointCodingK E b).e (A p.1) p.2, A, fun _ _ => rfl, hL, hR⟩

variable (E b)

/-- The interpreted ring of §6 is an `IntInterp` for `pointCodingK`. -/
theorem intInterp_of_squaring (P Q : E.points) (hB : CMBasisAllK E P Q)
    (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaringAllK E b P Q Sq) :
    IntInterp (pointCodingK E b) P := by
  obtain ⟨-, -, -, -, hM⟩ := interpretation_Z_diophK_of_basis E b P Q hB Sq hSq
  refine ⟨add_diophK E b, const_diophK E b, hM, fun m n hmn => ?_⟩
  have := @hB.2.1 (m, 0) (n, 0) (by simp only [zero_smul, add_zero]; exact hmn)
  exact (Prod.mk.inj this).1

/-- **Target 4a: Theorem 7.1.** With DPRM, a CM basis, a `K`-Diophantine squaring relation on
`Λ` and the §7 recognition premise, the native integers `ℤ ⊂ K` are Diophantine over `K`. -/
theorem theorem_7_1_natK (hD : DPRM_REDiophantine) (P Q : E.points)
    (hB : CMBasisAllK E P Q) (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaringAllK E b P Q Sq)
    (R : RecognitionPremiseAllK E b P) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = n) := by
  have h := natK_isDiophantine hD (intInterp_of_squaring E b P Q hB Sq hSq) R
  obtain ⟨m, k, sys, hs⟩ := h
  exact ⟨m, k, sys, fun x => (R.natK_iff x).symm.trans (hs x)⟩

end Recognition

end AllFieldsH10.AllFieldsCore.Wave3_SquaringAndRecognition

end


/-! # The arbitrary-`K` interface: Mahler bound, CM-compatible bases, `ℤ` in `K` -/

namespace AllFieldsH10.AllFieldsCore

open scoped TensorProduct
open FieldCoordinateEquations Sec6_EllipticDiophantine Wave3_SquaringAndRecognition

/-! ## 1. The general-degree Mahler bound for `F / K` -/

section Mahler

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- **General-degree Mahler bound.** For every extension of number fields `F / K` (in
particular `[F : K] = 2` and `[F : K] = 4`) and every `x ∈ F`, with
`χ_{F/K}(x) = U^m + c_{m-1} U^{m-1} + ⋯ + c₀`, `m = [F : K]`:
`[F : K] · h(x) ≤ ∑_{i < m} h(cᵢ) + ½ log([F : K] + 1)`. -/
theorem finrank_mul_weilHeight_le_charpoly (x : F) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) :=
  Wave5_MahlerDegreeFour.finrank_mul_weilHeight_le_charpoly_sum x

/-- Projective-height form: `[F : K] · h(x) ≤ h(c₀ : ⋯ : c_{m-1} : 1) + ½ log([F : K] + 1)`. -/
theorem finrank_mul_weilHeight_le_projHeight_charpoly (x : F) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
      MahlerLiftGenuine.projHeight K (Wave5_MahlerDegreeFour.charpolyCoeffs K x) +
        (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) :=
  (Wave5_MahlerDegreeFour.finrank_mul_weilHeight_le_charpolyCoeffs (K := K) x).1

/-- The bound for **any** monic multiple `P ∈ K[U]` of `χ_{F/K}(x)`. -/
theorem finrank_mul_weilHeight_le_of_charpoly_dvd {P : Polynomial K} (hP : P.Monic) {x : F}
    (hdvd : (Algebra.lmul K F x).charpoly ∣ P) :
    (Module.finrank K F : ℝ) * weilHeight F x ≤
      MahlerLiftGenuine.projHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) :=
  Wave5_MahlerDegreeFour.finrank_mul_weilHeight_le_of_charpoly_dvd hP hdvd

/-- The Mahler bound when `[F : K] = 2` (the case `ζ₃ ∈ K`). -/
theorem two_mul_weilHeight_le_charpoly (h2 : Module.finrank K F = 2) (x : F) :
    2 * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) + (1 / 2) * Real.log 3 := by
  have h := finrank_mul_weilHeight_le_charpoly (K := K) x
  have e : (Module.finrank K F : ℝ) = 2 := by rw [h2]; norm_num
  rw [e, show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h

/-- The Mahler bound when `[F : K] = 4` (the case `ζ₃ ∉ K`). -/
theorem four_mul_weilHeight_le_charpoly (h4 : Module.finrank K F = 4) (x : F) :
    4 * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) + (1 / 2) * Real.log 5 := by
  have h := finrank_mul_weilHeight_le_charpoly (K := K) x
  have e : (Module.finrank K F : ℝ) = 4 := by rw [h4]; norm_num
  rw [e, show (4 : ℝ) + 1 = 5 by norm_num] at h
  exact h

/-- **The `[F : K] ∈ {2, 4}` Mahler bound**, both cases at once. -/
theorem mahler_bound_two_or_four (h : Module.finrank K F = 2 ∨ Module.finrank K F = 4) (x : F) :
    (Module.finrank K F = 2 ∧ 2 * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) + (1 / 2) * Real.log 3) ∨
    (Module.finrank K F = 4 ∧ 4 * weilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        weilHeight K ((Algebra.lmul K F x).charpoly.coeff i) + (1 / 2) * Real.log 5) :=
  h.imp (fun h2 => ⟨h2, two_mul_weilHeight_le_charpoly h2 x⟩)
    (fun h4 => ⟨h4, four_mul_weilHeight_le_charpoly h4 x⟩)

/-- **Lemma 5.1 in general degree (arbitrary lifts).** For any lift `X ∈ K ⊗_ℚ F` of
`x = π(X)`, with `det(U - mult_X) = U^m + c_{m-1} U^{m-1} + ⋯ + c₀ ∈ K[U]`, `m = [F : ℚ]`:
`[F : K] · h(π X) ≤ ∑_{i < m} h(cᵢ) + ½ log([F : ℚ] + 1)`. -/
theorem finrank_mul_weilHeight_piMul_le (X : K ⊗[ℚ] F) :
    (Module.finrank K F : ℝ) * weilHeight F (MahlerLiftGenuine.piMul K F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) :=
  Wave5_MahlerDegreeFour.arbitraryLift_height_bound_full_sum X

end Mahler

/-! ## 2. Structure of a marked carrier over an arbitrary `K` -/

section Carrier

variable {K : Type} [Field K] (E : MarkedCarrierAllK K)

theorem MarkedCarrierAllK.finrank_pos : 0 < Module.finrank K E.F := by
  rcases E.finrank_two_or_four with h | h <;> omega

instance MarkedCarrierAllK.finiteF : Module.Finite K E.F :=
  Module.finite_of_finrank_pos E.finrank_pos

instance MarkedCarrierAllK.charZeroF [CharZero K] : CharZero E.F :=
  charZero_of_injective_algebraMap (algebraMap K E.F).injective

instance MarkedCarrierAllK.numberFieldF [NumberField K] : NumberField E.F :=
  NumberField.of_module_finite K E.F

/-- The canonical `K`-basis of `F`, indexed by `Fin [F : K]`. -/
noncomputable def MarkedCarrierAllK.basis : Module.Basis (Fin (Module.finrank K E.F)) K E.F :=
  Module.finBasis K E.F

theorem MarkedCarrierAllK.zeta_cube : E.zeta ^ 3 = 1 := by
  have h := E.zeta_eq
  linear_combination (E.zeta - 1) * h

theorem MarkedCarrierAllK.sigma_B_curve (x y : E.F) (h : y ^ 2 + E.B * y = x ^ 3) :
    E.sigma y ^ 2 + E.sigma E.B * E.sigma y = E.sigma x ^ 3 := by
  have := congrArg E.sigma h
  simpa using this

/-- No real embedding sends anything to a root of `X² + X + 1`. -/
theorem not_isReal_of_zeta {L : Type*} [Field L] (φ : L →+* ℂ) (z : L)
    (hz : z ^ 2 + z + 1 = 0) : ¬ NumberField.ComplexEmbedding.IsReal φ := by
  intro hφ
  have hc : (starRingEnd ℂ) (φ z) = φ z := by
    have := congrArg (fun ψ : L →+* ℂ => ψ z) ((NumberField.ComplexEmbedding.isReal_iff).1 hφ)
    simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
  have him : (φ z).im = 0 := Complex.conj_eq_iff_im.1 hc
  have h0 : φ z ^ 2 + φ z + 1 = 0 := by
    have := congrArg φ hz; simpa using this
  have hre := congrArg Complex.re h0
  simp [sq, him] at hre
  nlinarith [sq_nonneg ((φ z).re + 1/2)]

/-- **The carrier field `F` is totally complex, for every number field `K`** — real, complex
or mixed signature — because `ζ₃ ∈ F`. -/
instance MarkedCarrierAllK.isTotallyComplexF [NumberField K] :
    NumberField.IsTotallyComplex E.F :=
  ⟨fun v => by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex,
      NumberField.InfinitePlace.isReal_iff]
    exact not_isReal_of_zeta v.embedding E.zeta E.zeta_eq⟩

/-- **Mahler bound on a marked carrier** (`[F : K] ∈ {2, 4}`), for `x ∈ F`. -/
theorem MarkedCarrierAllK.mahler_bound [NumberField K] (x : E.F) :
    (Module.finrank K E.F : ℝ) * weilHeight E.F x ≤
      ∑ i : Fin (Module.finrank K E.F),
        weilHeight K ((Algebra.lmul K E.F x).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank K E.F : ℝ) + 1) :=
  finrank_mul_weilHeight_le_charpoly x

/-- **Lemma 5.1 on a marked carrier** (`[F : K] ∈ {2, 4}`), for arbitrary lifts
`X ∈ K ⊗_ℚ F`. -/
theorem MarkedCarrierAllK.mahler_bound_lift [NumberField K] (X : K ⊗[ℚ] E.F) :
    (Module.finrank K E.F : ℝ) * weilHeight E.F (MahlerLiftGenuine.piMul K E.F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] E.F) X).charpoly.natDegree,
        weilHeight K ((Algebra.lmul K (K ⊗[ℚ] E.F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) :=
  finrank_mul_weilHeight_piMul_le X

/-- The `{2, 4}` case split of the Mahler bound on a marked carrier. -/
theorem MarkedCarrierAllK.mahler_bound_two_or_four [NumberField K] (x : E.F) :
    (Module.finrank K E.F = 2 ∧ 2 * weilHeight E.F x ≤
      ∑ i : Fin (Module.finrank K E.F),
        weilHeight K ((Algebra.lmul K E.F x).charpoly.coeff i) + (1 / 2) * Real.log 3) ∨
    (Module.finrank K E.F = 4 ∧ 4 * weilHeight E.F x ≤
      ∑ i : Fin (Module.finrank K E.F),
        weilHeight K ((Algebra.lmul K E.F x).charpoly.coeff i) + (1 / 2) * Real.log 5) :=
  AllFieldsCore.mahler_bound_two_or_four E.finrank_two_or_four x

end Carrier

/-! ## 3. CM-compatible bases and `ℤ` in `K` -/

section Final

variable {K : Type} [Field K] (E : MarkedCarrierAllK K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K E.F)

/-- **The corrected CM-compatibility clause**: `Q = [ζ₃]P`, i.e. `[ζ₃]` acts on `a • P + b • Q`
by `(a, b) ↦ (-b, a - b)`. `CMBasisAllK` alone forgets this clause. -/
def CMCompatibleAllK (P Q : E.points) : Prop :=
  ∀ a b : ℤ, E.CMCoordinates (a • P + b • Q) ((-b) • P + (a - b) • Q)

/-- CM-compatibility says exactly that `[ζ₃]` acts on `Λ ≅ ℤ[ζ₃]` as multiplication by `ω`. -/
theorem cmCompatibleAllK_iff (P Q : E.points) :
    CMCompatibleAllK E P Q ↔
      ∀ z : EisensteinInt, E.CMCoordinates (phi P Q z) (phi P Q (EisensteinInt.omega * z)) := by
  constructor
  · intro h z
    have := h z.re z.im
    simpa [phi_apply, EisensteinInt.omega] using this
  · intro h a b
    have := h ⟨a, b⟩
    simpa [phi_apply, EisensteinInt.omega] using this

/-- `ConcreteCMRankOneAllK` gives a basis that is CM-compatible, not only a `CMBasisAllK`. -/
theorem exists_cmCompatibleBasis (hE : ConcreteCMRankOneAllK E) :
    ∃ P Q : E.points, CMBasisAllK E P Q ∧ CMCompatibleAllK E P Q := by
  obtain ⟨P, Q, hP, hinj, hΛ, hCM⟩ := hE
  exact ⟨P, Q, ⟨hP, hinj, hΛ⟩, hCM⟩

/-- `ConcreteCMRankOneAllK` is exactly the existence of a CM-compatible CM basis. -/
theorem concreteCMRankOneAllK_iff :
    ConcreteCMRankOneAllK E ↔ ∃ P Q : E.points, CMBasisAllK E P Q ∧ CMCompatibleAllK E P Q :=
  ⟨exists_cmCompatibleBasis E, fun ⟨P, Q, ⟨hP, hinj, hΛ⟩, hCM⟩ => ⟨P, Q, hP, hinj, hΛ, hCM⟩⟩

/-- **The squaring interface (Theorem 2.18 / 6.2).** Some relation on curve points is
Diophantine over `K` in the coordinates `pointCodingK E b` and is, on `Λ ≅ ℤ[ζ₃]`, exactly the
graph of `z ↦ z²`. -/
def DiophSquaringOnLambdaAllK (P Q : E.points) : Prop :=
  ∃ Sq : E.points → E.points → Prop, IsDiophSquaringAllK E b P Q Sq

/-- The CM action `[ζ₃]` on a CM-compatible basis is Diophantine over `K`: the graph of
multiplication by `ω` on `Λ` is cut out by `MarkedCarrierAllK.CMCoordinates`. -/
theorem cmAction_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => E.CMCoordinates (a 0) (a 1)) :=
  cm_diophK E b

/-- **Interpretation of `(ℤ, +, ·)` in `K`** on a CM-compatible basis: from a rank-one CM
carrier and the squaring interface, `ℤ · P` and the graphs of `+` and `·` on it are Diophantine
over `K`. -/
theorem interpretation_Z_allK (hE : ConcreteCMRankOneAllK E)
    (hSq : ∀ P Q : E.points, CMBasisAllK E P Q → CMCompatibleAllK E P Q →
      DiophSquaringOnLambdaAllK E b P Q) :
    ∃ P Q : E.points, CMBasisAllK E P Q ∧ CMCompatibleAllK E P Q ∧
      ∃ Sq : E.points → E.points → Prop, IsDiophSquaringAllK E b P Q Sq ∧
      (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hB, hCM⟩ := exists_cmCompatibleBasis E hE
  obtain ⟨Sq, hS⟩ := hSq P Q hB hCM
  obtain ⟨-, -, hZ, hA, hM⟩ := interpretation_Z_diophK_of_basis E b P Q hB Sq hS
  exact ⟨P, Q, hB, hCM, Sq, hS, hZ, hA, hM⟩

/-- **`ℤ` is Diophantine in `K`, on one given CM basis.** -/
theorem natIntegers_isDiophantine_allK_of_basis [NumberField K] (hD : DPRM_REDiophantine)
    (P Q : E.points) (hB : CMBasisAllK E P Q) (hSq : DiophSquaringOnLambdaAllK E b P Q)
    (R : RecognitionPremiseAllK E b P) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = n) := by
  obtain ⟨Sq, hS⟩ := hSq
  exact theorem_7_1_natK E b hD P Q hB Sq hS R

/-- **`ℤ` is Diophantine in an ARBITRARY number field `K`.** Hypotheses, for one marked
carrier `E_B / F` over `K` (`[F : K] ∈ {2, 4}`) and one `K`-basis `b` of `F`:

* `hD`: DPRM;
* `hE`: `Λ = [3]E_B(F)` is free of rank one over `ℤ[ζ₃]` with a CM-compatible basis;
* `hSq`: on every CM-**compatible** basis, squaring on `Λ` is `K`-Diophantine;
* `hR`: on every CM-**compatible** basis, the §7 recognition premise.

No hypothesis on the real or complex places of `K`. -/
theorem natIntegers_isDiophantine_allK [NumberField K] (hD : DPRM_REDiophantine)
    (hE : ConcreteCMRankOneAllK E)
    (hSq : ∀ P Q : E.points, CMBasisAllK E P Q → CMCompatibleAllK E P Q →
      DiophSquaringOnLambdaAllK E b P Q)
    (hR : ∀ P Q : E.points, CMBasisAllK E P Q → CMCompatibleAllK E P Q →
      RecognitionPremiseAllK E b P) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = n) := by
  obtain ⟨P, Q, hB, hCM⟩ := exists_cmCompatibleBasis E hE
  exact natIntegers_isDiophantine_allK_of_basis E b hD P Q hB (hSq P Q hB hCM) (hR P Q hB hCM)

end Final

/-! ## 4. The Wave 3 integration record -/

/-- **The residual arithmetic glue for an arbitrary number field `K`.** Exactly the inputs of
`natIntegers_isDiophantine_allK` for one marked carrier: the rank-one CM statement, the
squaring interface and the recognition premise, the last two only on CM-compatible bases.
Wave 3 fills `carrier` from `FieldSetupAllK` (`F = K(ζ₃)(√s)`), `squaring` from the tube/gate
test and `recognition` from the explicit semilocal recognition. -/
structure AllFieldsGlue (K : Type) [Field K] [NumberField K] : Type 1 where
  /-- The marked carrier `E_B / F` over `K`. -/
  carrier : MarkedCarrierAllK K
  /-- Index type of a `K`-basis of `F`. -/
  ιb : Type
  [fintypeιb : Fintype ιb]
  /-- A `K`-basis of `F`. -/
  basis : Module.Basis ιb K carrier.F
  cmRankOne : ConcreteCMRankOneAllK carrier
  squaring : ∀ P Q : carrier.points, CMBasisAllK carrier P Q → CMCompatibleAllK carrier P Q →
    DiophSquaringOnLambdaAllK carrier basis P Q
  recognition : ∀ P Q : carrier.points, CMBasisAllK carrier P Q →
    CMCompatibleAllK carrier P Q → RecognitionPremiseAllK carrier basis P

attribute [instance] AllFieldsGlue.fintypeιb

/-- **Master statement: `ℤ` is Diophantine in every number field `K`** carrying the glue. -/
theorem natIntegers_isDiophantine_allK_master {K : Type} [Field K] [NumberField K]
    (hD : DPRM_REDiophantine) (G : AllFieldsGlue K) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = n) :=
  natIntegers_isDiophantine_allK G.carrier G.basis hD G.cmRankOne G.squaring G.recognition

/-- The canonical-basis form: the glue may be stated with `E.basis` (index `Fin [F : K]`). -/
theorem natIntegers_isDiophantine_allK_finBasis {K : Type} [Field K] [NumberField K]
    (E : MarkedCarrierAllK K) (hD : DPRM_REDiophantine) (hE : ConcreteCMRankOneAllK E)
    (hSq : ∀ P Q : E.points, CMBasisAllK E P Q → CMCompatibleAllK E P Q →
      DiophSquaringOnLambdaAllK E E.basis P Q)
    (hR : ∀ P Q : E.points, CMBasisAllK E P Q → CMCompatibleAllK E P Q →
      RecognitionPremiseAllK E E.basis P) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = n) :=
  natIntegers_isDiophantine_allK E E.basis hD hE hSq hR

end AllFieldsH10.AllFieldsCore

#print axioms AllFieldsH10.AllFieldsCore.finrank_mul_weilHeight_le_charpoly
#print axioms AllFieldsH10.AllFieldsCore.finrank_mul_weilHeight_le_projHeight_charpoly
#print axioms AllFieldsH10.AllFieldsCore.finrank_mul_weilHeight_le_of_charpoly_dvd
#print axioms AllFieldsH10.AllFieldsCore.two_mul_weilHeight_le_charpoly
#print axioms AllFieldsH10.AllFieldsCore.four_mul_weilHeight_le_charpoly
#print axioms AllFieldsH10.AllFieldsCore.mahler_bound_two_or_four
#print axioms AllFieldsH10.AllFieldsCore.finrank_mul_weilHeight_piMul_le
#print axioms AllFieldsH10.AllFieldsCore.MarkedCarrierAllK.isTotallyComplexF
#print axioms AllFieldsH10.AllFieldsCore.MarkedCarrierAllK.mahler_bound
#print axioms AllFieldsH10.AllFieldsCore.MarkedCarrierAllK.mahler_bound_lift
#print axioms AllFieldsH10.AllFieldsCore.MarkedCarrierAllK.mahler_bound_two_or_four
#print axioms AllFieldsH10.AllFieldsCore.cmCompatibleAllK_iff
#print axioms AllFieldsH10.AllFieldsCore.concreteCMRankOneAllK_iff
#print axioms AllFieldsH10.AllFieldsCore.cmAction_diophK
#print axioms AllFieldsH10.AllFieldsCore.interpretation_Z_allK
#print axioms AllFieldsH10.AllFieldsCore.natIntegers_isDiophantine_allK_of_basis
#print axioms AllFieldsH10.AllFieldsCore.natIntegers_isDiophantine_allK
#print axioms AllFieldsH10.AllFieldsCore.natIntegers_isDiophantine_allK_master
#print axioms AllFieldsH10.AllFieldsCore.natIntegers_isDiophantine_allK_finBasis
