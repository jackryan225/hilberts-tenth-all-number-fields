import Mathlib

/-!
# §2.1–§2.2 Field setup for an ARBITRARY number field `K`

For every number field `K` (`[Field K] [NumberField K]`, **no** hypothesis on the signature:
`K = ℚ`, `K = ℚ(ζ₃)`, `K = ℚ(i)`, totally real, totally imaginary, mixed) this file constructs,
fully proved and with no custom axioms, the tower

  `K  ⊆  K₁ = K(ζ₃)  ⊆  F = K₁(√s) = K(√s, ζ₃)`.

1. **`K₁ = K(ζ₃)`.** `K₁ K = K[X]/(m)` where `m = zetaFactor K` is an irreducible factor of
   `X² + X + 1` over `K`. Hence `[K₁ : K] ∈ {1, 2}`, with `[K₁ : K] = 1 ↔ ζ₃ ∈ K` and
   `[K₁ : K] = 2 ↔ ζ₃ ∉ K`.
2. **Prime choice.** (Dirichlet) There are arbitrarily large — hence infinitely many — primes
   `s ≡ 1 (mod 3)` with `s ∤ disc K`, `s ∤ disc K₁` (so `s` is unramified in `𝓞 K` and in
   `𝓞 K₁`) and `s` not a square in `K₁`. Non-squareness uses only that a number field has
   finitely many subfields and that `ℚ(√s) ≠ ℚ(√t)` for distinct primes.
3. **`F = K₁(√s)`.** `FF K s = K₁[X]/(X² - s)` is a number field with `[F : K₁] = 2`,
   `[F : K] = 2 [K₁ : K] ∈ {2, 4}`, generated over `K` by `√s, ζ₃`, **totally complex** for
   every `K` (it contains a root of `X² + X + 1`), with the nontrivial `K₁`-automorphism `σ`,
   `σ √s = -√s`, `σ ζ₃ = ζ₃`, `σ ∘ σ = id`, and explicit finite `K`-bases
   (`fieldBasisAllK`, `towerBasis`).
4. **CRT single-place mark** and the counting lemmas, for an arbitrary number field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AllFieldsH10.FieldSetupAllK

open Polynomial NumberField IsDedekindDomain Function

/-! ## 4. Counting lemmas and the non-square lemmas -/

/-- **Prime-norm distinctness (integer core, Theorem 2.3 Step 1).** If `x ≡ t` and
`y ≡ -t (mod p)` for an odd prime `p ∤ t`, then `x ≠ y`. Applied with
`x = N(m₁)`, `y = N(n₁)`. -/
theorem norms_distinct_of_residue_neq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {t x y : ℤ}
    (ht : ¬ (p : ℤ) ∣ t) (hx : x ≡ t [ZMOD p]) (hy : y ≡ -t [ZMOD p]) : x ≠ y := by
  rintro rfl
  have h2 : (p : ℤ) ∣ 2 * t := by
    have := (hx.symm.trans hy)
    have := (Int.ModEq.dvd this)
    have h' : (p : ℤ) ∣ -(2 * t) := by convert this using 1; ring
    exact (dvd_neg).1 h'
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h2 with h | h
  · have : p ∣ 2 := by exact_mod_cast h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  · exact ht h

/-- Tuples in `(ℤ/3)ⁿ` (Kummer characters at `n` places) that are nontrivial at every place. -/
def nontrivialEverywhere (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Finset.univ.filter fun v => ∀ i, v i ≠ 0

theorem card_nontrivialEverywhere (n : ℕ) : (nontrivialEverywhere n).card = 2 ^ n := by
  classical
  have : nontrivialEverywhere n = Fintype.piFinset fun _ => (Finset.univ.erase (0 : ZMod 3)) := by
    ext v; simp [nontrivialEverywhere, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem]

/-- If `x² ∈ ℚ`, every element of `ℚ[x]` has the form `a + b x` with `a b : ℚ`. -/
theorem mem_span_one_of_sq_eq {L : Type*} [Field L] [Algebra ℚ L] {x : L} {q : ℚ}
    (hx : x ^ 2 = algebraMap ℚ L q) {y : L} (hy : y ∈ Algebra.adjoin ℚ {x}) :
    ∃ a b : ℚ, y = algebraMap ℚ L a + algebraMap ℚ L b * x := by
  let M : Submodule ℚ L := Submodule.span ℚ {1, x}
  have hxM : ∀ z ∈ M, x * z ∈ M := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
    refine Submodule.mem_span_pair.2 ⟨b * q, a, ?_⟩
    simp only [Algebra.smul_def, map_mul, mul_one]
    rw [← hx]; ring
  have hpow : ∀ n : ℕ, x ^ n ∈ M := by
    intro n; induction n with
    | zero => simpa using Submodule.subset_span (by simp : (1 : L) ∈ ({1, x} : Set L))
    | succ n ih => rw [pow_succ']; exact hxM _ ih
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  have : aeval x P ∈ M := by
    rw [aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow i)
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 this
  refine ⟨a, b, ?_⟩
  change aeval x P = _
  rw [← h]; simp [Algebra.smul_def]

theorem not_isSquare_prime_rat {s : ℕ} (hs : s.Prime) : ¬ IsSquare (s : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have : r ∣ s := ⟨r, hr⟩
  rcases (Nat.dvd_prime hs).1 this with h | h
  · subst h; simp at hr; exact hs.ne_one hr
  · subst h; have := hs.two_le; nlinarith

theorem not_isSquare_mul_primes {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) :
    ¬ IsSquare ((s * t : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have h1 : s ∣ r * r := hr ▸ dvd_mul_right s t
  have h2 : s ∣ r := (hs.dvd_mul.1 h1).elim id id
  obtain ⟨k, rfl⟩ := h2
  have : s * t = s * (k * (s * k)) := by rw [hr]; ring
  have ht' : t = k * (s * k) := Nat.eq_of_mul_eq_mul_left hs.pos this
  have : s ∣ t := ⟨k * k, by rw [ht']; ring⟩
  exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).1 this)

open IntermediateField in
theorem finite_primes_isSquare (K : Type*) [Field K] [NumberField K] :
    {s : ℕ | s.Prime ∧ IsSquare (s : K)}.Finite := by
  classical
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element ℚ K)
  choose r hr using fun s : {s : ℕ | s.Prime ∧ IsSquare (s : K)} => s.2.2
  have hsq : ∀ s : {s : ℕ | s.Prime ∧ IsSquare (s : K)},
      r s ^ 2 = algebraMap ℚ K ((s : ℕ) : ℚ) := fun s => by rw [map_natCast, hr s, sq]
  let f : {s : ℕ | s.Prime ∧ IsSquare (s : K)} → IntermediateField ℚ K := fun s => ℚ⟮r s⟯
  have hf : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hne' : (s : ℕ) ≠ t := fun h => hne (Subtype.ext h)
    have hint : ∀ u : {s : ℕ | s.Prime ∧ IsSquare (s : K)}, IsIntegral ℚ (r u) :=
      fun u => Algebra.IsIntegral.isIntegral _
    have hmem : r t ∈ Algebra.adjoin ℚ {r s} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hint s).isAlgebraic]
      change r t ∈ f s
      rw [hst]; exact IntermediateField.mem_adjoin_simple_self ℚ (r t)
    obtain ⟨a, b, hab⟩ := mem_span_one_of_sq_eq (hsq s) hmem
    have key : algebraMap ℚ K ((t : ℕ) : ℚ) =
        algebraMap ℚ K (a ^ 2 + b ^ 2 * ((s : ℕ) : ℚ)) + algebraMap ℚ K (2 * a * b) * r s := by
      rw [← hsq t, hab]; simp only [map_add, map_mul, map_pow, map_ofNat]; rw [← hsq s]; ring
    have hs := s.2.1; have ht := t.2.1
    by_cases ha : a = 0
    · subst ha
      apply not_isSquare_mul_primes hs ht hne'
      refine ⟨b * (s : ℕ), ?_⟩
      have : ((t : ℕ) : ℚ) = b ^ 2 * ((s : ℕ) : ℚ) :=
        (algebraMap ℚ K).injective (by simpa only [map_add, map_mul, map_pow, map_zero, zero_mul,
          zero_add, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      push_cast; rw [this]; ring
    by_cases hb : b = 0
    · subst hb
      apply not_isSquare_prime_rat ht
      refine ⟨a, ?_⟩
      have : ((t : ℕ) : ℚ) = a ^ 2 :=
        (algebraMap ℚ K).injective (by simpa only [map_add, map_mul, map_pow, map_zero, zero_mul,
          add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      rw [this]; ring
    apply not_isSquare_prime_rat hs
    set q : ℚ := (((t : ℕ) : ℚ) - (a ^ 2 + b ^ 2 * ((s : ℕ) : ℚ))) / (2 * a * b)
    have hq : r s = algebraMap ℚ K q := by
      have h2 : (2 * a * b) ≠ 0 := by positivity
      simp only [q, map_div₀, map_sub]
      rw [key]; field_simp; ring
    refine ⟨q, (algebraMap ℚ K).injective ?_⟩
    rw [← hsq s, hq]; simp [sq]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-! ## Dirichlet: unramified non-square primes in prescribed residue classes -/

/-- **Dirichlet + finiteness of quadratic subfields.** For any number field `L`, any modulus
`q ≠ 0`, any residue `a` prime to `q`, and any bounds `n, D`, there is a prime `s > n`,
`s ≡ a (mod q)`, `s > D`, `s ∤ disc L`, unramified in `𝓞 L`, and not a square in `L`. -/
theorem exists_prime_modEq_unramified_nonsquare (L : Type*) [Field L] [NumberField L]
    {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) (n D : ℕ) :
    ∃ s : ℕ, n < s ∧ D < s ∧ s.Prime ∧ s ≡ a [MOD q] ∧ ¬ (s : ℤ) ∣ discr L ∧
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(s : ℤ)}) ∧ ¬ IsSquare (s : L) := by
  obtain ⟨B, hB⟩ := (finite_primes_isSquare L).bddAbove
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (max n D) (max B (discr L).natAbs)) hq ha
  have hndvd : ¬ (p : ℤ) ∣ discr L := by
    intro h
    have h' : p ∣ (discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h; simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero L)) h'
    omega
  refine ⟨p, by omega, by omega, hp, hmod, hndvd, ?_, ?_⟩
  · exact (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp hp)).1 hndvd
  · intro hsq
    have := hB ⟨hp, hsq⟩
    omega

/-- A square in a subfield is a square in the overfield. -/
theorem not_isSquare_of_algebraMap {A B : Type*} [Field A] [Field B] [Algebra A B] {s : ℕ}
    (h : ¬ IsSquare (s : B)) : ¬ IsSquare (s : A) := by
  rintro ⟨r, hr⟩
  exact h ⟨algebraMap A B r, by rw [← map_mul, ← hr, map_natCast]⟩

/-! ## The polynomials `X² + X + 1` and `X² - s` -/

section Polys

variable (K : Type*) [Field K]

noncomputable def sqrtPoly (s : ℕ) : K[X] := X ^ 2 - C (s : K)

theorem natDegree_sqrtPoly (s : ℕ) : (sqrtPoly K s).natDegree = 2 := by
  unfold sqrtPoly; compute_degree!

theorem sqrtPoly_monic (s : ℕ) : (sqrtPoly K s).Monic := by
  unfold sqrtPoly; monicity!

theorem sqrtPoly_irreducible {s : ℕ} (hs : ¬ IsSquare (s : K)) : Irreducible (sqrtPoly K s) := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_sqrtPoly])
    (by rw [natDegree_sqrtPoly]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => hs ⟨x, ?_⟩
  have := (mem_roots (sqrtPoly_monic K s).ne_zero).1 hx
  simp [sqrtPoly, sub_eq_zero] at this
  rw [← this, sq]

noncomputable def zetaPoly : K[X] := X ^ 2 + X + 1

theorem natDegree_zetaPoly : (zetaPoly K).natDegree = 2 := by
  unfold zetaPoly; compute_degree!

theorem zetaPoly_monic : (zetaPoly K).Monic := by
  unfold zetaPoly; monicity!

/-- The minimal polynomial of `ζ₃` over `K`: an irreducible factor of `X² + X + 1`. It is
`X² + X + 1` itself when `ζ₃ ∉ K`, and a linear factor `X - ζ₃` when `ζ₃ ∈ K`. -/
noncomputable def zetaFactor : K[X] := (zetaPoly K).factor

theorem zetaFactor_irreducible : Irreducible (zetaFactor K) := irreducible_factor _

instance fact_irreducible_zetaFactor : Fact (Irreducible (zetaFactor K)) :=
  ⟨zetaFactor_irreducible K⟩

theorem zetaFactor_dvd : zetaFactor K ∣ zetaPoly K :=
  factor_dvd_of_natDegree_ne_zero (by rw [natDegree_zetaPoly]; norm_num)

theorem zetaFactor_ne_zero : zetaFactor K ≠ 0 := (zetaFactor_irreducible K).ne_zero

theorem one_le_natDegree_zetaFactor : 1 ≤ (zetaFactor K).natDegree :=
  (zetaFactor_irreducible K).natDegree_pos

theorem natDegree_zetaFactor_le_two : (zetaFactor K).natDegree ≤ 2 := by
  have := natDegree_le_of_dvd (zetaFactor_dvd K) (zetaPoly_monic K).ne_zero
  rwa [natDegree_zetaPoly] at this

theorem natDegree_zetaFactor : (zetaFactor K).natDegree = 1 ∨ (zetaFactor K).natDegree = 2 := by
  have h1 := one_le_natDegree_zetaFactor K
  have h2 := natDegree_zetaFactor_le_two K
  omega

/-- `X² + X + 1 = (X - z)(X + z + 1)` when `z² + z + 1 = 0`. -/
theorem zetaPoly_eq_mul {z : K} (hz : z ^ 2 + z + 1 = 0) :
    zetaPoly K = (X - C z) * (X + C (z + 1)) := by
  have h : C (z ^ 2 + z + 1) = (0 : K[X]) := by rw [hz, map_zero]
  simp only [map_add, map_pow, map_one] at h
  unfold zetaPoly
  simp only [map_add, map_one]
  linear_combination h

/-- `[K(ζ₃) : K] = 1` exactly when `ζ₃ ∈ K`. -/
theorem natDegree_zetaFactor_eq_one_iff :
    (zetaFactor K).natDegree = 1 ↔ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  constructor
  · intro h
    have hdeg : (zetaFactor K).degree = 1 := by
      rw [degree_eq_natDegree (zetaFactor_ne_zero K), h]; rfl
    obtain ⟨z, hz⟩ := exists_root_of_degree_eq_one hdeg
    obtain ⟨g, hg⟩ := zetaFactor_dvd K
    refine ⟨z, ?_⟩
    have : (zetaPoly K).eval z = 0 := by rw [hg, eval_mul, hz.eq_zero, zero_mul]
    simpa [zetaPoly] using this
  · rintro ⟨z, hz⟩
    have hdvd := zetaFactor_dvd K
    rw [zetaPoly_eq_mul K hz] at hdvd
    have h1 := one_le_natDegree_zetaFactor K
    rcases (zetaFactor_irreducible K).prime.dvd_or_dvd hdvd with h | h
    · have := natDegree_le_of_dvd h (X_sub_C_ne_zero z)
      rw [natDegree_X_sub_C] at this
      omega
    · have := natDegree_le_of_dvd h (X_add_C_ne_zero (z + 1))
      rw [natDegree_X_add_C] at this
      omega

/-- `[K(ζ₃) : K] = 2` exactly when `ζ₃ ∉ K`. -/
theorem natDegree_zetaFactor_eq_two_iff :
    (zetaFactor K).natDegree = 2 ↔ ¬ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  rw [← natDegree_zetaFactor_eq_one_iff]
  have := natDegree_zetaFactor K
  omega

/-- No real embedding sends anything to a root of `X²+X+1`. -/
theorem not_isReal_of_zeta {L : Type*} [Field L] (φ : L →+* ℂ) (z : L)
    (hz : z ^ 2 + z + 1 = 0) : ¬ ComplexEmbedding.IsReal φ := by
  intro hφ
  have hc : (starRingEnd ℂ) (φ z) = φ z := by
    have := congrArg (fun ψ : L →+* ℂ => ψ z) ((ComplexEmbedding.isReal_iff).1 hφ)
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  have him : (φ z).im = 0 := Complex.conj_eq_iff_im.1 hc
  have h0 : φ z ^ 2 + φ z + 1 = 0 := by
    have := congrArg φ hz; simpa using this
  have hre := congrArg Complex.re h0
  simp [sq, him] at hre
  nlinarith [sq_nonneg ((φ z).re + 1/2)]

/-- **Any number field containing a root of `X² + X + 1` is totally complex.** -/
theorem isTotallyComplex_of_zeta {L : Type*} [Field L] [NumberField L] (z : L)
    (hz : z ^ 2 + z + 1 = 0) : IsTotallyComplex L :=
  ⟨fun v => by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
    exact not_isReal_of_zeta v.embedding z hz⟩

end Polys

/-! ## `K₁ = K(ζ₃)`, of degree `1` or `2` over an arbitrary field `K` -/

section TowerOne

variable (K : Type*) [Field K]

/-- `K₁ = K(ζ₃)`. -/
abbrev K₁ : Type _ := AdjoinRoot (zetaFactor K)

instance : Module.Finite K (K₁ K) :=
  (AdjoinRoot.powerBasis (zetaFactor_ne_zero K)).finite

theorem finrank_K₁_eq_natDegree : Module.finrank K (K₁ K) = (zetaFactor K).natDegree := by
  rw [(AdjoinRoot.powerBasis (zetaFactor_ne_zero K)).finrank, AdjoinRoot.powerBasis_dim]

/-- **`[K(ζ₃) : K] ∈ {1, 2}` for every field `K`.** -/
theorem finrank_K₁ : Module.finrank K (K₁ K) = 1 ∨ Module.finrank K (K₁ K) = 2 := by
  rw [finrank_K₁_eq_natDegree]; exact natDegree_zetaFactor K

theorem finrank_K₁_eq_one_iff :
    Module.finrank K (K₁ K) = 1 ↔ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  rw [finrank_K₁_eq_natDegree]; exact natDegree_zetaFactor_eq_one_iff K

theorem finrank_K₁_eq_two_iff :
    Module.finrank K (K₁ K) = 2 ↔ ¬ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  rw [finrank_K₁_eq_natDegree]; exact natDegree_zetaFactor_eq_two_iff K

instance [NumberField K] : NumberField (K₁ K) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (K₁ K)).injective
  to_finiteDimensional := Module.Finite.trans K (K₁ K)

/-- `ζ₃ ∈ K₁`. -/
noncomputable abbrev zeta₁ : K₁ K := AdjoinRoot.root (zetaFactor K)

theorem zeta₁_eq : zeta₁ K ^ 2 + zeta₁ K + 1 = 0 := by
  obtain ⟨g, hg⟩ := zetaFactor_dvd K
  have h := congrArg (eval₂ (AdjoinRoot.of (zetaFactor K)) (zeta₁ K)) hg
  rw [eval₂_mul, AdjoinRoot.eval₂_root, zero_mul] at h
  rw [zetaPoly, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h
  exact h

/-- `K₁ = K(ζ₃)` is totally complex, for every number field `K`. -/
instance isTotallyComplex_K₁ [NumberField K] : IsTotallyComplex (K₁ K) :=
  isTotallyComplex_of_zeta (zeta₁ K) (zeta₁_eq K)

/-- `K₁` is generated over `K` by `ζ₃`. -/
theorem adjoin_zeta₁ : Algebra.adjoin K ({zeta₁ K} : Set (K₁ K)) = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top

end TowerOne

/-- **Infinitely many admissible primes.** For every number field `K` and every bound `n` there
is a prime `s > n` with `s ≡ 1 (mod 3)`, `s ∤ disc K`, `s ∤ disc K(ζ₃)`, unramified in `𝓞 K` and
in `𝓞 K(ζ₃)`, and not a square in `K(ζ₃)` (nor in `K`). -/
theorem exists_prime_unramified_nonsquare_K₁ (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ s : ℕ, n < s ∧ s.Prime ∧ s % 3 = 1 ∧ s ≠ 3 ∧
      ¬ (s : ℤ) ∣ discr K ∧ ¬ (s : ℤ) ∣ discr (K₁ K) ∧
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(s : ℤ)}) ∧
      Algebra.IsUnramifiedIn (𝓞 (K₁ K)) (Ideal.span {(s : ℤ)}) ∧
      ¬ IsSquare (s : K₁ K) ∧ ¬ IsSquare (s : K) := by
  obtain ⟨s, hn, hD, hp, hmod, hdisc₁, hunr₁, hsq⟩ :=
    exists_prime_modEq_unramified_nonsquare (K₁ K) (q := 3) (a := 1) (by norm_num)
      (by norm_num) n (discr K).natAbs
  have hdisc : ¬ (s : ℤ) ∣ discr K := by
    intro h
    have h' : s ∣ (discr K).natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h; simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) h'
    omega
  have hmod' : s % 3 = 1 := hmod
  refine ⟨s, hn, hp, hmod', by omega, hdisc, hdisc₁, ?_, hunr₁, hsq,
    not_isSquare_of_algebraMap (A := K) (B := K₁ K) hsq⟩
  exact (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).1 hdisc

/-- The admissible primes form an infinite set. -/
theorem infinite_admissible_primes (K : Type*) [Field K] [NumberField K] :
    {s : ℕ | s.Prime ∧ s % 3 = 1 ∧
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(s : ℤ)}) ∧
      Algebra.IsUnramifiedIn (𝓞 (K₁ K)) (Ideal.span {(s : ℤ)}) ∧
      ¬ IsSquare (s : K₁ K)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨s, hn, hp, hmod, -, -, -, hu, hu₁, hsq, -⟩ := exists_prime_unramified_nonsquare_K₁ K n
  exact ⟨s, ⟨hp, hmod, hu, hu₁, hsq⟩, hn⟩

/-! ## `F = K₁(√s) = K(√s, ζ₃)`, of degree `2` or `4` over `K` -/

section Tower

variable (K : Type*) [Field K] (s : ℕ) [hs : Fact (¬ IsSquare (s : K₁ K))]

instance fact_irreducible_sqrtPoly : Fact (Irreducible (sqrtPoly (K₁ K) s)) :=
  ⟨sqrtPoly_irreducible (K₁ K) hs.out⟩

/-- `F = K(√s, ζ₃) = K₁(√s)`. -/
abbrev FF : Type _ := AdjoinRoot (sqrtPoly (K₁ K) s)

instance : Module.Finite (K₁ K) (FF K s) :=
  (AdjoinRoot.powerBasis (sqrtPoly_monic (K₁ K) s).ne_zero).finite

theorem finrank_FF_K₁ : Module.finrank (K₁ K) (FF K s) = 2 := by
  rw [(AdjoinRoot.powerBasis (sqrtPoly_monic (K₁ K) s).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_sqrtPoly]

instance : IsScalarTower K (K₁ K) (FF K s) := inferInstance

instance : Module.Finite K (FF K s) := Module.Finite.trans (K₁ K) (FF K s)

theorem finrank_FF_eq : Module.finrank K (FF K s) = 2 * (zetaFactor K).natDegree := by
  rw [← Module.finrank_mul_finrank K (K₁ K) (FF K s), finrank_K₁_eq_natDegree, finrank_FF_K₁,
    mul_comm]

/-- **`[F : K] ∈ {2, 4}` for every field `K`.** -/
theorem finrank_FF : Module.finrank K (FF K s) = 2 ∨ Module.finrank K (FF K s) = 4 := by
  rw [finrank_FF_eq]
  rcases natDegree_zetaFactor K with h | h <;> rw [h] <;> simp

/-- `[F : K] = 2` exactly when `ζ₃ ∈ K`. -/
theorem finrank_FF_eq_two_iff :
    Module.finrank K (FF K s) = 2 ↔ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  rw [finrank_FF_eq, ← natDegree_zetaFactor_eq_one_iff]; omega

/-- `[F : K] = 4` exactly when `ζ₃ ∉ K`. -/
theorem finrank_FF_eq_four_iff :
    Module.finrank K (FF K s) = 4 ↔ ¬ ∃ z : K, z ^ 2 + z + 1 = 0 := by
  rw [finrank_FF_eq, ← natDegree_zetaFactor_eq_two_iff]; omega

theorem finrank_FF_pos : 0 < Module.finrank K (FF K s) := by
  rcases finrank_FF K s with h | h <;> omega

instance [NumberField K] : NumberField (FF K s) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (FF K s)).injective
  to_finiteDimensional := Module.Finite.trans K (FF K s)

/-- `√s ∈ F`. -/
noncomputable abbrev sqrtS : FF K s := AdjoinRoot.root (sqrtPoly (K₁ K) s)

/-- `ζ₃ ∈ F`. -/
noncomputable abbrev zeta : FF K s := algebraMap (K₁ K) (FF K s) (zeta₁ K)

theorem sqrtS_sq : sqrtS K s ^ 2 = (s : FF K s) := by
  have := AdjoinRoot.eval₂_root (sqrtPoly (K₁ K) s)
  rw [sqrtPoly, eval₂_sub, eval₂_X_pow, eval₂_C, map_natCast, sub_eq_zero] at this
  exact this

theorem zeta_eq : zeta K s ^ 2 + zeta K s + 1 = 0 := by
  have := congrArg (algebraMap (K₁ K) (FF K s)) (zeta₁_eq K)
  simp only [map_add, map_pow, map_one, map_zero] at this
  exact this

theorem zeta_cube : zeta K s ^ 3 = 1 := by
  have h := zeta_eq K s
  linear_combination (zeta K s - 1) * h

theorem zeta_ne_one [CharZero K] : zeta K s ≠ 1 := by
  intro h
  have h3 := zeta_eq K s
  rw [h] at h3
  have : CharZero (FF K s) := charZero_of_injective_algebraMap (algebraMap K (FF K s)).injective
  norm_num at h3

/-! ### `F` is totally complex for EVERY number field `K` -/

theorem isComplex_FF [NumberField K] (v : InfinitePlace (FF K s)) : v.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
  exact not_isReal_of_zeta v.embedding (zeta K s) (zeta_eq K s)

theorem not_isReal_FF [NumberField K] (v : InfinitePlace (FF K s)) : ¬ v.IsReal :=
  InfinitePlace.not_isReal_iff_isComplex.2 (isComplex_FF K s v)

/-- **`F = K(√s, ζ₃)` has no real embedding, for any number field `K` whatsoever.** -/
instance isTotallyComplex_FF [NumberField K] : IsTotallyComplex (FF K s) := ⟨isComplex_FF K s⟩

/-! ### The involution `σ` of `F` over `K₁ = K(ζ₃)` -/

/-- The `K₁`-algebra map `√s ↦ -√s` of `F`. -/
noncomputable def sigmaHom : FF K s →ₐ[K₁ K] FF K s :=
  AdjoinRoot.liftAlgHom (sqrtPoly (K₁ K) s) (Algebra.ofId (K₁ K) (FF K s)) (-sqrtS K s) (by
    have h := sqrtS_sq K s
    simp only [sqrtPoly, eval₂_sub, eval₂_X_pow, eval₂_natCast, neg_sq, h, map_natCast, sub_self])

@[simp] theorem sigmaHom_root : sigmaHom K s (sqrtS K s) = -sqrtS K s := by
  simp only [sigmaHom, AdjoinRoot.liftAlgHom_root]

theorem sigmaHom_comp_sigmaHom :
    (sigmaHom K s).comp (sigmaHom K s) = AlgHom.id (K₁ K) (FF K s) := by
  apply AdjoinRoot.algHom_ext
  simp

/-- **The nontrivial `K₁`-automorphism `σ` of `F = K₁(√s)`**: `σ √s = -√s`, `σ|_{K(ζ₃)} = id`. -/
noncomputable def sigma : FF K s ≃ₐ[K₁ K] FF K s :=
  AlgEquiv.ofAlgHom (sigmaHom K s) (sigmaHom K s) (sigmaHom_comp_sigmaHom K s)
    (sigmaHom_comp_sigmaHom K s)

theorem sigma_sqrtS : sigma K s (sqrtS K s) = -sqrtS K s := sigmaHom_root K s

theorem sigma_zeta : sigma K s (zeta K s) = zeta K s := (sigma K s).commutes (zeta₁ K)

theorem sigma_algebraMap (x : K₁ K) :
    sigma K s (algebraMap (K₁ K) (FF K s) x) = algebraMap (K₁ K) (FF K s) x :=
  (sigma K s).commutes x

theorem sigma_sigma (x : FF K s) : sigma K s (sigma K s x) = x :=
  congrArg (fun f : FF K s →ₐ[K₁ K] FF K s => f x) (sigmaHom_comp_sigmaHom K s)

/-- `σ² = 1` in the group `Aut(F / K₁)`. -/
theorem sigma_mul_sigma : sigma K s * sigma K s = 1 :=
  AlgEquiv.ext fun x => sigma_sigma K s x

theorem sigma_sq : sigma K s ^ 2 = 1 := by rw [sq, sigma_mul_sigma]

theorem sqrtS_ne_zero : sqrtS K s ≠ 0 := by
  intro h
  have h2 := sqrtS_sq K s
  rw [h, zero_pow two_ne_zero] at h2
  have h3 : ((s : K₁ K)) = 0 := by
    apply (algebraMap (K₁ K) (FF K s)).injective
    rw [map_natCast, map_zero, ← h2]
  exact hs.out ⟨0, by simp [h3]⟩

theorem sigma_ne_refl [NeZero (2 : K)] : sigma K s ≠ AlgEquiv.refl := by
  intro h
  have := sigma_sqrtS K s
  rw [h] at this
  change sqrtS K s = -sqrtS K s at this
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at this
  have h2 : (2 : FF K s) ≠ 0 := by
    have := (map_ne_zero (algebraMap K (FF K s))).2 (NeZero.ne (2 : K))
    rwa [map_ofNat] at this
  exact sqrtS_ne_zero K s ((mul_eq_zero.1 this).resolve_left h2)

theorem sigma_ne_one [NeZero (2 : K)] : sigma K s ≠ 1 := sigma_ne_refl K s

/-- `σ` as a `K`-automorphism of `F` (the form used by the marked carrier). -/
noncomputable def sigmaK : FF K s ≃ₐ[K] FF K s := (sigma K s).restrictScalars K

theorem sigmaK_apply (x : FF K s) : sigmaK K s x = sigma K s x := rfl

theorem sigmaK_sqrtS : sigmaK K s (sqrtS K s) = -sqrtS K s := sigma_sqrtS K s

theorem sigmaK_zeta : sigmaK K s (zeta K s) = zeta K s := sigma_zeta K s

theorem sigmaK_sigmaK (x : FF K s) : sigmaK K s (sigmaK K s x) = x := sigma_sigma K s x

theorem sigmaK_ne_refl [NeZero (2 : K)] : sigmaK K s ≠ AlgEquiv.refl := by
  intro h
  apply sigma_ne_refl K s
  ext x
  exact congrArg (fun f : FF K s ≃ₐ[K] FF K s => f x) h

/-! ### Generators and `K`-bases of `F` -/

theorem adjoin_sqrtS_zeta :
    Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s)) = ⊤ := by
  set A := Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s))
  have hbase : ∀ x : K₁ K, algebraMap (K₁ K) (FF K s) x ∈ A := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.2
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (aeval_mem_adjoin_singleton K _)
  rw [eq_top_iff]
  intro y _
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (hbase _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)

/-- **The finite `K`-basis of `F`**, indexed by `Fin [F : K]` (`[F : K] ∈ {2, 4}`). -/
noncomputable def fieldBasisAllK : Module.Basis (Fin (Module.finrank K (FF K s))) K (FF K s) :=
  Module.finBasis K (FF K s)

/-- The power `K`-basis `1, ζ₃, …` of `K₁ = K(ζ₃)` (of length `[K₁ : K] ∈ {1, 2}`). -/
noncomputable def zetaBasis : Module.Basis (Fin (zetaFactor K).natDegree) K (K₁ K) :=
  (AdjoinRoot.powerBasis (zetaFactor_ne_zero K)).basis.reindex
    (finCongr (AdjoinRoot.powerBasis_dim (zetaFactor_ne_zero K)))

theorem zetaBasis_apply (i : Fin (zetaFactor K).natDegree) :
    zetaBasis K i = zeta₁ K ^ (i : ℕ) := by
  simp [zetaBasis]

/-- The `K₁`-basis `1, √s` of `F = K₁(√s)`. -/
noncomputable def sqrtBasis : Module.Basis (Fin 2) (K₁ K) (FF K s) :=
  (AdjoinRoot.powerBasis (sqrtPoly_monic (K₁ K) s).ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim (sqrtPoly_monic (K₁ K) s).ne_zero).trans
      (natDegree_sqrtPoly (K₁ K) s)))

theorem sqrtBasis_apply (j : Fin 2) : sqrtBasis K s j = sqrtS K s ^ (j : ℕ) := by
  simp [sqrtBasis]

/-- The explicit monomial `K`-basis `ζ₃^i · √s^j` (`i < [K₁ : K]`, `j < 2`) of `F`. -/
noncomputable def towerBasis :
    Module.Basis (Fin (zetaFactor K).natDegree × Fin 2) K (FF K s) :=
  (zetaBasis K).smulTower (sqrtBasis K s)

theorem towerBasis_apply (ij : Fin (zetaFactor K).natDegree × Fin 2) :
    towerBasis K s ij = zeta K s ^ (ij.1 : ℕ) * sqrtS K s ^ (ij.2 : ℕ) := by
  rw [towerBasis, Module.Basis.smulTower_apply, zetaBasis_apply, sqrtBasis_apply,
    Algebra.smul_def, map_pow]

theorem card_towerBasis_index :
    Fintype.card (Fin (zetaFactor K).natDegree × Fin 2) = Module.finrank K (FF K s) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_FF_eq, mul_comm]

end Tower

/-! ## 3. CRT single-place mark -/

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- CRT single-place mark in a Dedekind domain. -/
theorem exists_singlePlaceMark_dedekind {p N : ℕ} (hpN : Nat.Coprime p N)
    (hp0 : ((p : ℤ) : R) ≠ 0)
    (a : HeightOneSpectrum R) (ha : ((p : ℤ) : R) ∈ a.asIdeal) (u : R) :
    ∃ A₀ : R, a.intValuation A₀ = WithZero.exp (-1 : ℤ) ∧
      (∀ b : HeightOneSpectrum R, ((p : ℤ) : R) ∈ b.asIdeal → b ≠ a → b.intValuation A₀ = 1) ∧
      A₀ - u ∈ Ideal.span {(N : R)} := by
  classical
  let P := {b : HeightOneSpectrum R // ((p : ℤ) : R) ∈ b.asIdeal}
  have hfin : Finite P := by
    have := Ideal.finite_factors (I := Ideal.span {((p : ℤ) : R)})
      (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
    have h' : {b : HeightOneSpectrum R | ((p : ℤ) : R) ∈ b.asIdeal} =
        {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {((p : ℤ) : R)}} := by
      ext v; simp [Ideal.dvd_span_singleton]
    have hs : {b : HeightOneSpectrum R | ((p : ℤ) : R) ∈ b.asIdeal}.Finite := by
      rw [h']; exact this
    exact hs.to_subtype
  obtain ⟨π, hπ⟩ := a.intValuation_exists_uniformizer
  let I : Option P → Ideal R
    | none => Ideal.span {(N : R)}
    | some b => b.1.asIdeal ^ (if b.1 = a then 2 else 1)
  let tgt : Option P → R
    | none => u
    | some b => if b.1 = a then π else 1
  have hcopN : ∀ b : HeightOneSpectrum R, ((p : ℤ) : R) ∈ b.asIdeal →
      IsCoprime b.asIdeal (Ideal.span {(N : R)}) := by
    intro b hb
    have hc : IsCoprime ((p : ℤ) : R) ((N : ℤ) : R) :=
      (Nat.isCoprime_iff_coprime.2 hpN).map (Int.castRingHom R)
    obtain ⟨x, y, hxy⟩ := hc
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨x * ((p : ℤ) : R), b.asIdeal.mul_mem_left _ hb, y * ((N : ℤ) : R), ?_, ?_⟩
    · simpa using Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self (N : R))
    · exact hxy
  have hcop : Pairwise (IsCoprime on I) := by
    rintro (_ | b) (_ | b') hne
    · exact absurd rfl hne
    · exact ((hcopN b'.1 b'.2).pow_left).symm
    · exact (hcopN b.1 b.2).pow_left
    · have hne' : b.1 ≠ b'.1 := fun h => hne (congrArg some (Subtype.ext h))
      have : IsCoprime b.1.asIdeal b'.1.asIdeal :=
        Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne b.1.isMaximal b'.1.isMaximal
          fun h => hne' (HeightOneSpectrum.ext h))
      exact this.pow
  obtain ⟨A₀, hA₀⟩ := Ideal.pi_quotient_surjective hcop (fun i => Ideal.Quotient.mk (I i) (tgt i))
  have hmem : ∀ i, A₀ - tgt i ∈ I i := fun i => Ideal.Quotient.eq.1 (hA₀ i)
  refine ⟨A₀, ?_, ?_, ?_⟩
  · have h := hmem (some ⟨a, ha⟩)
    simp only [I, tgt, ↓reduceIte] at h
    have hle : a.intValuation (A₀ - π) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
      (a.intValuation_le_pow_iff_mem _ 2).2 h
    have hlt : a.intValuation (A₀ - π) < a.intValuation π := by
      rw [hπ]; refine lt_of_le_of_lt hle ?_
      rw [WithZero.exp_lt_exp]; norm_num
    have := Valuation.map_add_eq_of_lt_left a.intValuation hlt
    rw [add_sub_cancel] at this
    rw [this, hπ]
  · intro b hb hba
    have h := hmem (some ⟨b, hb⟩)
    simp only [I, tgt, hba, ↓reduceIte, pow_one] at h
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hA
    exact b.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using b.asIdeal.sub_mem hA h))
  · exact hmem none

/-- The single-place mark `(1,0,…,0)` above `p`, with `A₀ ≡ u (mod N)`, in `𝓞 F`,
stated with the field valuations used by `SinglePlaceMark`. -/
theorem exists_singlePlaceMark {F : Type*} [Field F] [NumberField F] {p N : ℕ} (hp : p.Prime)
    (hpN : Nat.Coprime p N) (a : HeightOneSpectrum (𝓞 F))
    (ha : ((p : ℤ) : 𝓞 F) ∈ a.asIdeal) (u : 𝓞 F) :
    ∃ A₀ : 𝓞 F,
      a.valuation F (algebraMap (𝓞 F) F A₀) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
      (∀ b : HeightOneSpectrum (𝓞 F), ((p : ℤ) : 𝓞 F) ∈ b.asIdeal → b ≠ a →
        b.valuation F (algebraMap (𝓞 F) F A₀) = 1) ∧
      A₀ - u ∈ Ideal.span {(N : 𝓞 F)} := by
  have hp0 : ((p : ℤ) : 𝓞 F) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.ne_zero
  obtain ⟨A₀, h1, h2, h3⟩ := exists_singlePlaceMark_dedekind hpN hp0 a ha u
  refine ⟨A₀, ?_, fun b hb hba => ?_, h3⟩
  · rw [HeightOneSpectrum.valuation_of_algebraMap, h1]; rfl
  · rw [HeightOneSpectrum.valuation_of_algebraMap, h2 b hb hba]

/-- The paper's normalization: `A₀ ≡ 1 (mod 6)` when `p ∤ 6`. -/
theorem exists_singlePlaceMark_mod_six {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (hp6 : Nat.Coprime p 6) (a : HeightOneSpectrum (𝓞 F))
    (ha : ((p : ℤ) : 𝓞 F) ∈ a.asIdeal) :
    ∃ A₀ : 𝓞 F,
      a.valuation F (algebraMap (𝓞 F) F A₀) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
      (∀ b : HeightOneSpectrum (𝓞 F), ((p : ℤ) : 𝓞 F) ∈ b.asIdeal → b ≠ a →
        b.valuation F (algebraMap (𝓞 F) F A₀) = 1) ∧
      A₀ - 1 ∈ Ideal.span {(6 : 𝓞 F)} := by
  simpa using exists_singlePlaceMark hp hp6 a ha 1

/-! ## Packaged §2.1–§2.2 statement for an ARBITRARY number field `K` -/

/-- **Field setup, packaged, for every number field `K`.** There is a prime `s ≡ 1 (mod 3)`,
unramified in `K` and in `K₁ = K(ζ₃)`, not a square in `K₁`, such that `F = K₁(√s)` (built as
the tower `FF K s`) is a totally complex number field with `[K₁ : K] ∈ {1, 2}`,
`[F : K] ∈ {2, 4}`, generated over `K` by `√s, ζ₃`, carrying the nontrivial `K₁`-involution `σ`
(`σ √s = -√s`, `σ ζ₃ = ζ₃`, `σ² = 1`). -/
theorem exists_fieldSetupAllK (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ (s : ℕ) (hs : ¬ IsSquare (s : K₁ K)), n < s ∧ s.Prime ∧ s % 3 = 1 ∧
      ¬ (s : ℤ) ∣ discr K ∧ ¬ (s : ℤ) ∣ discr (K₁ K) ∧
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(s : ℤ)}) ∧
      Algebra.IsUnramifiedIn (𝓞 (K₁ K)) (Ideal.span {(s : ℤ)}) ∧
      letI : Fact (¬ IsSquare (s : K₁ K)) := ⟨hs⟩
      ((Module.finrank K (K₁ K) = 1 ∨ Module.finrank K (K₁ K) = 2) ∧
        Module.finrank (K₁ K) (FF K s) = 2 ∧
        (Module.finrank K (FF K s) = 2 ∨ Module.finrank K (FF K s) = 4) ∧
        (Module.finrank K (FF K s) = 2 ↔ ∃ z : K, z ^ 2 + z + 1 = 0) ∧
        IsTotallyComplex (FF K s) ∧
        (∀ v : InfinitePlace (FF K s), v.IsComplex) ∧
        sqrtS K s ^ 2 = (s : FF K s) ∧ zeta K s ^ 2 + zeta K s + 1 = 0 ∧
        Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s)) = ⊤ ∧
        sigma K s ≠ 1 ∧ sigma K s ^ 2 = 1 ∧ (∀ x, sigma K s (sigma K s x) = x) ∧
        sigma K s (sqrtS K s) = -sqrtS K s ∧ sigma K s (zeta K s) = zeta K s ∧
        Nonempty (Module.Basis (Fin (Module.finrank K (FF K s))) K (FF K s))) := by
  obtain ⟨s, hn, hp, hmod, -, hdisc, hdisc₁, hunr, hunr₁, hs, -⟩ :=
    exists_prime_unramified_nonsquare_K₁ K n
  let _ : Fact (¬ IsSquare (s : K₁ K)) := ⟨hs⟩
  exact ⟨s, hs, hn, hp, hmod, hdisc, hdisc₁, hunr, hunr₁, finrank_K₁ K, finrank_FF_K₁ K s,
    finrank_FF K s, finrank_FF_eq_two_iff K s, inferInstance, isComplex_FF K s, sqrtS_sq K s,
    zeta_eq K s, adjoin_sqrtS_zeta K s, sigma_ne_one K s, sigma_sq K s, sigma_sigma K s,
    sigma_sqrtS K s, sigma_zeta K s, ⟨fieldBasisAllK K s⟩⟩

/-- Ideal-level distinctness: residues `t` and `-t` mod an odd prime `p ∤ t` on positive
norms force `(m) ≠ (n)` (positivity of norms is the totally-complex input of Step 1). -/
theorem span_ne_of_norm_residue {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (hodd : p ≠ 2) {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) {m n : 𝓞 F}
    (hm : Algebra.norm ℤ m ≡ t [ZMOD p]) (hn : Algebra.norm ℤ n ≡ -t [ZMOD p])
    (hmpos : 0 < Algebra.norm ℤ m) (hnpos : 0 < Algebra.norm ℤ n) :
    Ideal.span {m} ≠ Ideal.span {n} := by
  intro h
  have h' := congrArg Ideal.absNorm h
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at h'
  apply norms_distinct_of_residue_neq hp hodd ht hm hn
  omega

end AllFieldsH10.FieldSetupAllK

#print axioms AllFieldsH10.FieldSetupAllK.exists_prime_modEq_unramified_nonsquare
#print axioms AllFieldsH10.FieldSetupAllK.exists_prime_unramified_nonsquare_K₁
#print axioms AllFieldsH10.FieldSetupAllK.infinite_admissible_primes
#print axioms AllFieldsH10.FieldSetupAllK.finrank_K₁
#print axioms AllFieldsH10.FieldSetupAllK.finrank_K₁_eq_one_iff
#print axioms AllFieldsH10.FieldSetupAllK.finrank_FF
#print axioms AllFieldsH10.FieldSetupAllK.finrank_FF_eq_two_iff
#print axioms AllFieldsH10.FieldSetupAllK.finrank_FF_eq_four_iff
#print axioms AllFieldsH10.FieldSetupAllK.isTotallyComplex_K₁
#print axioms AllFieldsH10.FieldSetupAllK.isTotallyComplex_FF
#print axioms AllFieldsH10.FieldSetupAllK.sigma
#print axioms AllFieldsH10.FieldSetupAllK.sigma_sqrtS
#print axioms AllFieldsH10.FieldSetupAllK.sigma_zeta
#print axioms AllFieldsH10.FieldSetupAllK.sigma_sq
#print axioms AllFieldsH10.FieldSetupAllK.sigma_ne_one
#print axioms AllFieldsH10.FieldSetupAllK.sigmaK
#print axioms AllFieldsH10.FieldSetupAllK.adjoin_sqrtS_zeta
#print axioms AllFieldsH10.FieldSetupAllK.fieldBasisAllK
#print axioms AllFieldsH10.FieldSetupAllK.towerBasis_apply
#print axioms AllFieldsH10.FieldSetupAllK.exists_singlePlaceMark
#print axioms AllFieldsH10.FieldSetupAllK.exists_singlePlaceMark_mod_six
#print axioms AllFieldsH10.FieldSetupAllK.span_ne_of_norm_residue
#print axioms AllFieldsH10.FieldSetupAllK.card_nontrivialEverywhere
#print axioms AllFieldsH10.FieldSetupAllK.exists_fieldSetupAllK
