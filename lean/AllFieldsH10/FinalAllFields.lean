import AllFieldsH10.OAI_VerbatimSpecs
import AllFieldsH10.Sec3_DirectOAI_ABCOddContact
import AllFieldsH10.UniformSubrings
import AllFieldsH10.ExplicitSemilocalAndDenef
import AllFieldsH10.FieldSetupAllK
import AllFieldsH10.AllFieldsCore

/-!
# Hilbert's Tenth Problem over every number field: end-to-end capstones

This module wires the six component modules together. Nothing here adds a hypothesis that is
not already a hypothesis of a component theorem; what each capstone proves unconditionally and
what it still takes as an explicit classical input is stated in its docstring.

1. **§3 odd-contact height bound, unconditional** (`sec3_odd_contact_height`,
   `sec3_odd_contact_height_weilHeight`, `abc_single_exponent`): directly from OpenAI's compiled
   `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`, with no `abc` hypothesis. The verbatim
   OAI statement is kernel-checked against the compiled theorem (`sharp_higher_abc_verbatim`).
2. **The marked carrier `F = K(ζ₃, √s)` for every number field `K`** (`carrierOfSetup`,
   `exists_admissible_setup`): the `carrier` field of `AllFieldsCore.AllFieldsGlue` is
   constructed unconditionally from `FieldSetupAllK`, for every `B ≠ 0`.
3. **End-to-end uniform subring polynomial** (`uniform_subring_polynomial_master`,
   `uniform_subring_polynomial_of_fieldSetup`): `AllFieldsCore.natIntegers_isDiophantine_allK_master`
   feeds `UniformSubrings.uniform_subring_polynomial_of_isDiophantine_all_fields`, giving ONE
   polynomial `F_K ∈ ℤ[X, W₁, …, W_s]` with integer witnesses that defines `ℤ` in every unital
   subring `R ⊆ K`, for every number field `K` (including totally imaginary `K`), *given* DPRM and
   the classical inputs listed in `AllFieldsGlue` (rank-one CM curve, squaring on `Λ`, §7
   recognition premise).
4. **Explicit Diophantine building blocks** (`semilocal_ring_seven_var_mvPoly`,
   `semilocal_ring_seven_var_soundness`, `eisenstein_Z_diophantine_mvPoly`).

## What is *not* discharged here

`Sec3_DirectOAI_ABCOddContact` and `ExplicitSemilocalAndDenef` do not discharge any hypothesis
of `natIntegers_isDiophantine_allK_master` directly:

* the height clauses inside `NumeratorNormCertificate` are produced by the hypothesis
  `RecognitionPremiseAllK.sound`, not taken as a separate global hypothesis, so the §3 bound
  (stated for `genuineOddContactNorm` at `S210`, `Θ8`) cannot be plugged in without restructuring
  `RecognitionPremiseAllK`;
* the semilocal-ring membership used by `RecognitionPremiseAllK.Loc` is user-supplied data of the
  premise, and `semilocal_ring_explicit_seven_var` itself still takes `HasseMinkowskiTernary` as a
  hypothesis;
* `ExplicitSemilocalAndDenef.EisensteinInt` and `AllFieldsCore.EisensteinInt` are distinct types,
  and `IsDiophSquaringAllK` concerns squaring on curve points, not `ℤ ⊂ ℤ[ζ₃]`.

The one `AllFieldsGlue` field that *is* discharged is `carrier` (by `FieldSetupAllK`).
-/

set_option autoImplicit false

namespace AllFieldsH10.FinalAllFields

open IsDedekindDomain NumberField
open AllFieldsH10.AllFieldsCore
open AllFieldsH10.AllFieldsCore.Wave3_SquaringAndRecognition

/-! ## 1. Section 3: unconditional odd-contact height bound from OAI's `sharp_higher_abc` -/

section Sec3

open AllFieldsH10.Sec3_DirectOAI_ABCOddContact

/-- The verbatim `ComparatorChallenges/SharpHigherABC.lean` statement holds: it is inhabited by
the compiled `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`. -/
theorem sharp_higher_abc_verbatim : AllFieldsH10.SharpHigherAbcSpec :=
  OAI_VerbatimSpecs.sharpHigherAbcSpec_holds

/-- **Single-exponent `abc` over every number field, unconditionally**:
`h(x) ≤ (4/3) R_K(x) + C_K` for `x ≠ 0, 1`, from `sharp_higher_abc`. -/
theorem abc_single_exponent (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 →
      genuineWeilHeight K x ≤ (4 / 3 : ℝ) * radicalK x + C :=
  abc_single_exponent_unconditional K

/-- **Jaswal–Ryan §3 over every number field, unconditionally** (no `abc` hypothesis):
for `x ∈ K \ Θ₈`, `h(x) ≤ C₀ · M_S(G(x))^{1/d}` and `h(x) ≤ C₁ · M_S(G(x))`, where `S` is the set
of primes above `2, 3, 5, 7` and `M_S` is the odd-contact norm. -/
theorem sec3_odd_contact_height (K : Type) [Field K] [NumberField K] :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        C₀ * genuineOddContactNorm K S210 (GΘ Θ8 x) ^ (1 / (Module.finrank ℚ K : ℝ))) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤ C₁ * genuineOddContactNorm K S210 (GΘ Θ8 x)) :=
  sec3_odd_contact_height_unconditional K

/-- `Sec3`'s height and `AllFieldsCore`'s height are the same function. -/
theorem genuineWeilHeight_eq_weilHeight (K : Type) [Field K] [NumberField K] (x : K) :
    genuineWeilHeight K x = AllFieldsCore.weilHeight K x := rfl

/-- The §3 bound stated with `AllFieldsCore.weilHeight`, the height used in
`NumeratorNormCertificate`. -/
theorem sec3_odd_contact_height_weilHeight (K : Type) [Field K] [NumberField K] :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      AllFieldsCore.weilHeight K x ≤
        C₀ * genuineOddContactNorm K S210 (GΘ Θ8 x) ^ (1 / (Module.finrank ℚ K : ℝ))) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      AllFieldsCore.weilHeight K x ≤ C₁ * genuineOddContactNorm K S210 (GΘ Θ8 x)) :=
  sec3_odd_contact_height_unconditional K

end Sec3

/-! ## 2. The marked carrier `F = K(ζ₃)(√s)` for every number field `K` -/

section Carrier

open AllFieldsH10.FieldSetupAllK

/-- **The marked carrier of `AllFieldsCore`, built from `FieldSetupAllK`.** For every number
field `K`, every `s` not a square in `K(ζ₃)` and every `B ≠ 0` in `F = K(ζ₃)(√s)`, the curve
`E_B : y² + B y = x³` over `F` with `[F : K] ∈ {2, 4}`, `ζ₃, √s ∈ F` and the involution
`σ` (`σ √s = -√s`, `σ ζ₃ = ζ₃`). -/
noncomputable def carrierOfSetup (K : Type) [Field K] [NumberField K] (s : ℕ)
    [Fact (¬ IsSquare (s : K₁ K))] (B : FF K s) (hB : B ≠ 0) : MarkedCarrierAllK K where
  F := FF K s
  finrank_two_or_four := finrank_FF K s
  B := B
  B_ne_zero := hB
  sqrtS := sqrtS K s
  zeta := zeta K s
  zeta_eq := zeta_eq K s
  sigma := sigmaK K s
  sigma_sqrtS := sigmaK_sqrtS K s
  sigma_zeta := sigmaK_zeta K s

/-- **Admissible field setups exist for every number field `K`, unconditionally**: there are
arbitrarily large primes `s ≡ 1 (mod 3)`, unramified in `K` and `K(ζ₃)`, not squares in `K(ζ₃)`;
for each, `F = K(ζ₃)(√s)` is a totally complex number field with `[F : K] ∈ {2, 4}`. -/
theorem exists_admissible_setup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ s : ℕ, n < s ∧ s.Prime ∧ s % 3 = 1 ∧ ¬ IsSquare (s : K₁ K) ∧
      ∀ _ : Fact (¬ IsSquare (s : K₁ K)),
        (Module.finrank K (FF K s) = 2 ∨ Module.finrank K (FF K s) = 4) ∧
        IsTotallyComplex (FF K s) := by
  obtain ⟨s, hs, hn, hp, hmod, -⟩ := exists_fieldSetupAllK K n
  exact ⟨s, hn, hp, hmod, hs, fun _ => ⟨finrank_FF K s, inferInstance⟩⟩

end Carrier

/-! ## 3. `ℤ` is Diophantine in `K`, and ONE uniform polynomial for every subring -/

section Uniform

open AllFieldsH10.UniformSubrings (DefinesNativeIntegers DefinesIntegersInRing)

/-- The two `IsDiophantine` predicates (`AllFieldsCore`, `UniformSubrings`) coincide. -/
theorem isDiophantine_core_iff_uniform {K : Type} [Field K] (P : K → Prop) :
    AllFieldsCore.IsDiophantine P ↔ UniformSubrings.IsDiophantine P := Iff.rfl

/-- **End-to-end uniform subring theorem for every number field `K`.**
From DPRM and the classical inputs bundled in `AllFieldsGlue K` (a marked carrier, a rank-one
CM-compatible basis of `Λ = [3]E_B(F)`, a `K`-Diophantine squaring relation on `Λ`, and the §7
recognition premise), there is ONE polynomial `F_K ∈ ℤ[X, W₁, …, W_s]` (`s > 0`) such that

* every integer `n` has integer witnesses `w ∈ ℤ^s` with `F_K(n, w) = 0`;
* `F_K` defines `ℤ` in `K`;
* `F_K` defines `ℤ` in **every** unital subring `R ⊆ K`.

No hypothesis on the real or complex places of `K`. -/
theorem uniform_subring_polynomial_master {K : Type} [Field K] [NumberField K]
    (hD : DPRM_REDiophantine) (G : AllFieldsGlue K) :
    ∃ (s : ℕ), 0 < s ∧ ∃ F_K : MvPolynomial (Fin (s + 1)) ℤ,
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      DefinesNativeIntegers (K := K) F_K ∧
      (∀ (R : Subring K), DefinesIntegersInRing R F_K) :=
  UniformSubrings.uniform_subring_polynomial_of_isDiophantine_all_fields
    (natIntegers_isDiophantine_allK_master hD G)

open AllFieldsH10.FieldSetupAllK in
/-- **`ℤ` is Diophantine in `K` on the concrete carrier `F = K(ζ₃)(√s)`.** The `carrier` input
of `AllFieldsGlue` is discharged by `carrierOfSetup`; the remaining inputs are DPRM, the rank-one
CM statement, squaring on `Λ` and the §7 recognition premise for that carrier. -/
theorem natIntegers_isDiophantine_of_fieldSetup (K : Type) [Field K] [NumberField K] (s : ℕ)
    [Fact (¬ IsSquare (s : K₁ K))] (B : FF K s) (hB : B ≠ 0) (hD : DPRM_REDiophantine)
    (hE : ConcreteCMRankOneAllK (carrierOfSetup K s B hB))
    (hSq : ∀ P Q : (carrierOfSetup K s B hB).points,
      CMBasisAllK (carrierOfSetup K s B hB) P Q → CMCompatibleAllK (carrierOfSetup K s B hB) P Q →
      DiophSquaringOnLambdaAllK (carrierOfSetup K s B hB) (carrierOfSetup K s B hB).basis P Q)
    (hR : ∀ P Q : (carrierOfSetup K s B hB).points,
      CMBasisAllK (carrierOfSetup K s B hB) P Q → CMCompatibleAllK (carrierOfSetup K s B hB) P Q →
      RecognitionPremiseAllK (carrierOfSetup K s B hB) (carrierOfSetup K s B hB).basis P) :
    AllFieldsCore.IsDiophantine (fun x : K => ∃ n : ℤ, x = n) :=
  natIntegers_isDiophantine_allK_finBasis (carrierOfSetup K s B hB) hD hE hSq hR

open AllFieldsH10.FieldSetupAllK in
/-- **End-to-end uniform subring theorem on the concrete carrier `F = K(ζ₃)(√s)`**, for every
number field `K`: as `uniform_subring_polynomial_master`, with the carrier built by
`FieldSetupAllK`. -/
theorem uniform_subring_polynomial_of_fieldSetup (K : Type) [Field K] [NumberField K] (s : ℕ)
    [Fact (¬ IsSquare (s : K₁ K))] (B : FF K s) (hB : B ≠ 0) (hD : DPRM_REDiophantine)
    (hE : ConcreteCMRankOneAllK (carrierOfSetup K s B hB))
    (hSq : ∀ P Q : (carrierOfSetup K s B hB).points,
      CMBasisAllK (carrierOfSetup K s B hB) P Q → CMCompatibleAllK (carrierOfSetup K s B hB) P Q →
      DiophSquaringOnLambdaAllK (carrierOfSetup K s B hB) (carrierOfSetup K s B hB).basis P Q)
    (hR : ∀ P Q : (carrierOfSetup K s B hB).points,
      CMBasisAllK (carrierOfSetup K s B hB) P Q → CMCompatibleAllK (carrierOfSetup K s B hB) P Q →
      RecognitionPremiseAllK (carrierOfSetup K s B hB) (carrierOfSetup K s B hB).basis P) :
    ∃ (r : ℕ), 0 < r ∧ ∃ F_K : MvPolynomial (Fin (r + 1)) ℤ,
      (∀ n : ℤ, ∃ w : Fin r → ℤ,
        F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      DefinesNativeIntegers (K := K) F_K ∧
      (∀ (R : Subring K), DefinesIntegersInRing R F_K) :=
  UniformSubrings.uniform_subring_polynomial_of_isDiophantine_all_fields
    (natIntegers_isDiophantine_of_fieldSetup K s B hB hD hE hSq hR)

end Uniform

/-! ## 4. Explicit Diophantine building blocks -/

section Explicit

open AllFieldsH10.ExplicitSemilocalAndDenef

variable {K : Type*} [Field K] [NumberField K]

/-- **Semilocal ring `⋂_{w | p₀} O_{K,w}` by two explicit integer polynomials in 8 variables
(7 witnesses)**, over every number field `K` (Lemma M2.5). Hypotheses: odd primes `p₀, q, q'`,
pairwise distinct and unramified in `K`, `ℓ` a non-square mod every prime above `p₀ q q'`, and
**Hasse–Minkowski** for the two ternary forms (`HasseMinkowskiTernary`, an explicit `Prop`
hypothesis). -/
theorem semilocal_ring_seven_var_mvPoly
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
    z ∈ SemilocalRing K p₀ ↔
      ∃ z₁ X₂ X₃ X₄ Y₂ Y₃ Y₄ : K,
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₁ p₀ q ℓ) = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₂ p₀ q' ℓ) = 0 :=
  (semilocal_ring_explicit_seven_var hp₀ hp₀_odd hq hq_odd hq' hq'_odd hpq hpq' hqq'
    hunram_p₀ hunram_q hunram_q' hns_p₀ hns_q hns_q' hHM₁ hHM₂ z).symm.trans
    (semilocalSevenVarPred_iff_mvPoly K p₀ q q' ℓ z)

/-- **Unconditional soundness of the 7-witness system** (no Hasse–Minkowski): a common zero of
`semilocalPoly₁`, `semilocalPoly₂` lies in `⋂_{w | p₀} O_{K,w}`. -/
theorem semilocal_ring_seven_var_soundness
    {p₀ q q' ℓ : ℕ} (hp₀ : Nat.Prime p₀) (hp₀_odd : p₀ ≠ 2)
    (hq : Nat.Prime q) (hq' : Nat.Prime q') (hpq : p₀ ≠ q) (hpq' : p₀ ≠ q')
    (hunram : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        w.valuation K (p₀ : K) = WithZero.exp (-1))
    (hns : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      (p₀ : NumberField.RingOfIntegers K) ∈ w.asIdeal →
        ¬ IsSquare (Ideal.Quotient.mk w.asIdeal (ℓ : NumberField.RingOfIntegers K)))
    {z : K}
    (hz : ∃ z₁ X₂ X₃ X₄ Y₂ Y₃ Y₄ : K,
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₁ p₀ q ℓ) = 0 ∧
        MvPolynomial.eval₂ (Int.castRingHom K) ![z, z₁, X₂, X₃, X₄, Y₂, Y₃, Y₄]
          (semilocalPoly₂ p₀ q' ℓ) = 0) :
    z ∈ SemilocalRing K p₀ :=
  semilocal_seven_var_soundness hp₀ hp₀_odd hq hq' hpq hpq' hunram hns
    ((semilocalSevenVarPred_iff_mvPoly K p₀ q q' ℓ z).2 hz)

/-- **`ℤ ⊂ ℤ[ζ₃]` by one explicit integer polynomial in 6 variables** (5 witnesses),
unconditionally, pure Mathlib (Denef-type Pell argument). -/
theorem eisenstein_Z_diophantine_mvPoly (x : ExplicitSemilocalAndDenef.EisensteinInt) :
    (∃ n : ℤ, x = (n : ExplicitSemilocalAndDenef.EisensteinInt)) ↔
      ∃ u v h s t : ExplicitSemilocalAndDenef.EisensteinInt,
        MvPolynomial.eval₂ (Int.castRingHom ExplicitSemilocalAndDenef.EisensteinInt)
          ![x, u, v, h, s, t] ExplicitSemilocalAndDenef.EisensteinInt.eisensteinDefMvPoly = 0 :=
  ExplicitSemilocalAndDenef.EisensteinInt.eisenstein_pell_Z_diophantine_mvPoly x

end Explicit

end AllFieldsH10.FinalAllFields
