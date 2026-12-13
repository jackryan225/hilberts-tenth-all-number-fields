# Hilbert's Tenth Problem over Every Number Field — Lean 4 formalization

Lean 4 / Mathlib formalization accompanying *"Hilbert's Tenth Problem over Every Number Field"*,
joint mathematical work of **Manvir Jaswal** and **Jack Ryan**. Lean development by Jack Ryan.

The development works over an **arbitrary** number field `K` (`[Field K] [NumberField K]`):
there is no `IsTotallyReal`, `IsTotallyComplex` or signature hypothesis anywhere, so totally
imaginary fields such as `ℚ(i)` and cyclotomic fields are covered. The §3 height bound is proved
by calling OpenAI's compiled theorem `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` directly.

> **Scope in one sentence.** What is proved unconditionally is the §3 odd-contact height bound,
> the field setup `F = K(ζ₃)(√s)`, the uniform-subring reduction, and the explicit
> Diophantine building blocks. The final statement "`ℤ` is Diophantine in `K`" (and hence the
> uniform subring polynomial) is proved **conditionally**: DPRM and three arithmetic inputs
> (rank-one CM curve, squaring on `Λ`, §7 recognition) are explicit theorem hypotheses. See
> [Formalization scope & explicit classical inputs](#formalization-scope--explicit-classical-inputs).

## Pinned versions

| Component | Version |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.34.1` (`lean/lean-toolchain`) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lean/lakefile.toml`, `lean/lake-manifest.json`) |
| OpenAI `openai/math` | `0a7d702ba75db81ba09de7600adeefcd637588c1` (same toolchain and Mathlib rev as above) |

## Modules

All Lean sources are under `lean/`. Counts: physical lines; `theorem`/`lemma` and
`def`/`abbrev`/`structure`/`instance`/`class` declarations at line start.

| File | Lines | Thm/lemma | Defs | What it proves |
|---|---:|---:|---:|---|
| `AllFieldsH10/OAI_VerbatimSpecs.lean` | 122 | 4 | 8 | Verbatim `ComparatorChallenges` statements of `sharp_higher_abc` (`SharpHigherABC.lean`) and `coverage`/`solve_correct`/`prescribed_correct` (`EffectiveVojta.lean`), each stated over OAI's own definitions and **inhabited by the compiled OAI theorem**, so the kernel certifies the verbatim statement is the one OAI proved. |
| `AllFieldsH10/Sec3_DirectOAI_ABCOddContact.lean` | 1081 | 59 | 19 | §3 over every number field, from `sharp_higher_abc` with no `abc` hypothesis: single-exponent `abc`, degree-6 Belyi map, Lemma 3.1, parity count, Prop. 3.2, Theorem B height bound (`κ = 1` and `κ = 1/d`), `sec3_odd_contact_height_unconditional`. Also a direct `ℙ¹` truncated-Vojta specialization (`direct_vojta_8mark`, which takes `TruncatedVojtaP1` as a hypothesis and is not used by the capstones). |
| `AllFieldsH10/UniformSubrings.lean` | 1387 | 42 | 13 | Pure Mathlib. Anisotropic binary combiner, denominator polynomial `Q_K(t) = (t²−p₁)(t²−p₂)(t²−p₁p₂)` (Dirichlet, quadratic reciprocity, Hensel, CRT), and `uniform_subring_polynomial_of_isDiophantine_all_fields`: if `ℤ` is Diophantine in `K`, ONE polynomial `F_K ∈ ℤ[X, W₁..W_s]` with integer witnesses defines `ℤ` in every unital subring `R ⊆ K`. |
| `AllFieldsH10/FieldSetupAllK.lean` | 790 | 70 | 26 | Pure Mathlib. Tower `K → K(ζ₃) → F = K(ζ₃)(√s)` for arbitrary `K`: infinitely many admissible primes `s`, `[F:K] ∈ {2,4}`, `F` totally complex, involution `σ`, bases, single-place marks (`exists_fieldSetupAllK`). |
| `AllFieldsH10/AllFieldsCore.lean` | 4840 | 320 | 82 | Pure Mathlib. General-degree Mahler bound, Diophantine coding of `E_B(F)` over `K`, Pell/Eisenstein interpretation of `(ℤ,+,·)` on `ℤ·P`, DPRM pullback, §7 recognition, `CMCompatibleAllK`, `natIntegers_isDiophantine_allK_master` (conditional; see below). |
| `AllFieldsH10/ExplicitSemilocalAndDenef.lean` | 2666 | 93 | 33 | Pure Mathlib. Finite-field pigeonhole sumsets, Hensel on `K_w`, quaternion norm-form local characterization, explicit 7-witness integer-polynomial system for `⋂_{w∣p₀} O_{K,w}` (soundness unconditional; completeness under `HasseMinkowskiTernary`), `ℤ ⊂ ℤ[ζ₃]` by one explicit polynomial (`eisenstein_pell_Z_diophantine_mvPoly`). |
| `AllFieldsH10/FinalAllFields.lean` | 294 | 13 | 1 | End-to-end capstones (below). |
| `AllFieldsH10.lean` | 7 | 0 | 0 | Imports all 7 modules. |
| `Check/AxiomsSweep.lean` | 65 | 0 | 2 | Axiom sweep over every constant of every `AllFieldsH10.*` module. |

Total for the 7 `AllFieldsH10/*.lean` modules: **11 180 lines, 601 theorems/lemmas, 182 definitions**
(the sweep below counts 1 606 kernel constants, 901 of them with non-internal names).

## Capstone theorems (`AllFieldsH10.FinalAllFields`)

| Theorem | Status |
|---|---|
| `sharp_higher_abc_verbatim : AllFieldsH10.SharpHigherAbcSpec` | Unconditional (it *is* OAI's compiled theorem). |
| `abc_single_exponent K : ∃ C, ∀ x ≠ 0, 1, h(x) ≤ (4/3)·R_K(x) + C` | Unconditional. |
| `sec3_odd_contact_height K` (and `…_weilHeight`, stated with `AllFieldsCore.weilHeight`) | **Unconditional**: for `x ∉ Θ₈`, `h(x) ≤ C₀·M_S(G(x))^{1/d}` and `h(x) ≤ C₁·M_S(G(x))`, `S` = primes above 2,3,5,7. |
| `carrierOfSetup K s B hB : MarkedCarrierAllK K` | Unconditional construction of the carrier `E_B / F`, `F = K(ζ₃)(√s)`. |
| `exists_admissible_setup K n` | Unconditional: arbitrarily large admissible `s`; `[F:K] ∈ {2,4}`, `F` totally complex. |
| `uniform_subring_polynomial_master hD G` | Conditional on `hD : DPRM_REDiophantine` and `G : AllFieldsGlue K`. Conclusion: `∃ s > 0, ∃ F_K : MvPolynomial (Fin (s+1)) ℤ`, integer witnesses for every `n : ℤ`, `F_K` defines `ℤ` in `K` and in every `R : Subring K`. |
| `natIntegers_isDiophantine_of_fieldSetup`, `uniform_subring_polynomial_of_fieldSetup` | As above, with the `carrier` input discharged by `carrierOfSetup`; remaining hypotheses: DPRM, `ConcreteCMRankOneAllK`, squaring, recognition for that carrier. |
| `semilocal_ring_seven_var_mvPoly` | `z ∈ ⋂_{w∣p₀} O_{K,w} ↔ ∃ 7 witnesses, semilocalPoly₁ = semilocalPoly₂ = 0`, under the stated prime conditions and two `HasseMinkowskiTernary` hypotheses. |
| `semilocal_ring_seven_var_soundness` | Unconditional direction (no Hasse–Minkowski). |
| `eisenstein_Z_diophantine_mvPoly` | Unconditional: `x ∈ ℤ ⊆ ℤ[ζ₃] ↔ ∃ u v h s t, eisensteinDefMvPoly(x,u,v,h,s,t) = 0`. |

## Formalization scope & explicit classical inputs

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound`. There is no
`sorry`, `admit`, `native_decide` or `axiom`. Classical results that are **not** formalized enter
only as explicit hypotheses (`Prop` arguments or fields of a structure argument):

**Proved unconditionally (from Mathlib + OpenAI's compiled `sharp_higher_abc`):**

* the §3 odd-contact height bound over every number field (`sec3_odd_contact_height`);
* the field setup `F = K(ζ₃)(√s)` and the marked carrier for every `K` and `B ≠ 0`;
* the general-degree Mahler bound and its `[F:K] ∈ {2,4}` cases;
* the Diophantine coding of curve points over `K`, the Pell step of the interpretation of `ℤ`;
* the reduction "`ℤ` Diophantine in `K` ⇒ one uniform integer polynomial for every subring";
* soundness of the explicit semilocal system; `ℤ ⊂ ℤ[ζ₃]` by an explicit polynomial.

**Explicit classical inputs that remain hypotheses:**

| Input | Where | Role |
|---|---|---|
| `DPRM_REDiophantine` | `AllFieldsCore` | Davis–Putnam–Robinson–Matiyasevich (r.e. ⇒ Diophantine over `ℕ`); not in Mathlib. |
| `AllFieldsGlue.cmRankOne : ConcreteCMRankOneAllK E` | `AllFieldsCore` | Existence of a marked CM curve `E_B : y² + By = x³` over `F` with `Λ = [3]E_B(F)` free of rank one over `ℤ[ζ₃]` with a CM-compatible basis (the ABHS-type rank-one CM input). |
| `AllFieldsGlue.squaring` (`DiophSquaringOnLambdaAllK`) | `AllFieldsCore` | A `K`-Diophantine relation that is the graph of `z ↦ z²` on `Λ ≅ ℤ[ζ₃]` (Thm 2.18/6.2: the local formal-group / tube-gate input), required only on CM-compatible bases. |
| `AllFieldsGlue.recognition` (`RecognitionPremiseAllK`) | `AllFieldsCore` | The §7 recognition premise: a Diophantine local predicate `Loc`, its soundness (producing a `NumeratorNormCertificate`, whose height clauses are part of this premise) and completeness at every integer (formal-group input). |
| `HasseMinkowskiTernary` (×2) | `ExplicitSemilocalAndDenef` | Local–global principle for the two pure ternary quaternion forms; needed only for the completeness direction of the semilocal system. |
| `TruncatedVojtaP1` | `Sec3_DirectOAI_ABCOddContact` | Hypothesis of the optional `direct_vojta_8mark` only; not used by any capstone. |

**Not discharged across modules.** `Sec3_DirectOAI_ABCOddContact` and `ExplicitSemilocalAndDenef`
do not discharge any hypothesis of `natIntegers_isDiophantine_allK_master`: the height clauses of
`NumeratorNormCertificate` are produced inside `RecognitionPremiseAllK.sound` (not a separate
hypothesis), the semilocal membership is part of `RecognitionPremiseAllK.Loc`, and
`ExplicitSemilocalAndDenef.EisensteinInt` is a different type from `AllFieldsCore.EisensteinInt`.
The only `AllFieldsGlue` field discharged is `carrier` (by `FieldSetupAllK`). The bridge
`genuineWeilHeight_eq_weilHeight` (by `rfl`) states the §3 bound in `AllFieldsCore`'s height for
future use.

**Trust base.** Mathlib at the pinned rev and the `OAI` library compiled from the pinned
`openai/math` checkout. `#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` reports
`[propext, Classical.choice, Quot.sound]`.

## How `lakefile.toml` links `OAI`

```toml
[[lean_lib]]
name = "OAI"
srcDir = "../../openai-math-0a7d702b/lean"
```

`OAI` is compiled from source as a library of this package. Only the modules that are imported
(transitively) get built. `srcDir` is relative to `lean/`, so the `openai/math` checkout must sit
**next to** this repository, under the directory name `openai-math-0a7d702b`. `openai/math` at
this commit uses the same toolchain and Mathlib rev, so no other dependency is needed for the
imported modules.

## Reproduction

```sh
mkdir work && cd work
git clone https://github.com/openai/math.git openai-math-0a7d702b
git -C openai-math-0a7d702b checkout 0a7d702ba75db81ba09de7600adeefcd637588c1
git clone <this repository> hilberts-tenth-all-number-fields
cd hilberts-tenth-all-number-fields/lean
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get          # Mathlib oleans
lake build AllFieldsH10     # builds the needed OAI modules, then AllFieldsH10
lake env lean Check/AxiomsSweep.lean
for m in AllFieldsH10 AllFieldsH10.OAI_VerbatimSpecs AllFieldsH10.Sec3_DirectOAI_ABCOddContact \
         AllFieldsH10.UniformSubrings AllFieldsH10.FieldSetupAllK AllFieldsH10.AllFieldsCore \
         AllFieldsH10.ExplicitSemilocalAndDenef AllFieldsH10.FinalAllFields; do
  lake env leanchecker "$m"
done
shasum -a 256 -c SHA256SUMS   # from the repository root
```

## Verification record

Run on 2026-12-13 (macOS, Lean `v4.34.1`).

**`lake build AllFieldsH10`**: exit 0, 0 errors, 0 warnings.

```
✔ [10493/10494] Built AllFieldsH10 (13s)
Build completed successfully (10494 jobs).
```

**`lake env lean Check/AxiomsSweep.lean`**: exit 0.

```
modules swept (8): [AllFieldsH10.OAI_VerbatimSpecs,
 AllFieldsH10.Sec3_DirectOAI_ABCOddContact,
 AllFieldsH10.UniformSubrings,
 AllFieldsH10.FieldSetupAllK,
 AllFieldsH10.AllFieldsCore,
 AllFieldsH10.ExplicitSemilocalAndDenef,
 AllFieldsH10.FinalAllFields,
 AllFieldsH10]
total constants checked: 1606
user declarations checked (non-internal names): 901
axioms used (union): [Quot.sound, Classical.choice, propext]
violations: 0
'OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every `#print axioms` in the sweep (the 4 `OAI_VerbatimSpecs.*_holds` theorems and the 13
`FinalAllFields` declarations) prints `[propext, Classical.choice, Quot.sound]`. As a negative
control, removing `Classical.choice` from the allowed list makes the sweep fail with exit 1
(`violations: 967`).

**`lake env leanchecker <module>`** (re-checks each module's declarations in the kernel; imports
are loaded from their `.olean`s):

```
AllFieldsH10 exit=0 time=13s
AllFieldsH10.OAI_VerbatimSpecs exit=0 time=12s
AllFieldsH10.Sec3_DirectOAI_ABCOddContact exit=0 time=6s
AllFieldsH10.UniformSubrings exit=0 time=6s
AllFieldsH10.FieldSetupAllK exit=0 time=7s
AllFieldsH10.AllFieldsCore exit=0 time=8s
AllFieldsH10.ExplicitSemilocalAndDenef exit=0 time=20s
AllFieldsH10.FinalAllFields exit=0 time=23s
```

All 8 runs exit 0 with no output. Mathlib and `OAI` are not re-checked with `--fresh`.

**Keyword scan** `grep -rnE '\b(sorry|admit|native_decide|axiom)\b' AllFieldsH10/ Check/`: 6
matching lines, all inside doc comments or string literals (`ExplicitSemilocalAndDenef.lean:16`,
`UniformSubrings.lean:8`, `AllFieldsCore.lean:127`, `Check/AxiomsSweep.lean:9,10,45`); none is
code.

**`shasum -a 256 -c SHA256SUMS`**: all files `OK`.

## History note

The first commit's `OAI_VerbatimSpecs.lean` re-declared OAI's definitions inside the `OAI.*`
namespaces. Once the compiled `OAI` library was linked, the two could not be imported together
(`environment already contains 'OAI.NumberTheory.Vojta.Unbounded.tupleHeight'`). The module now
imports the compiled OAI modules and proves each verbatim specification from OAI's theorem.
