import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc
import OAI.NumberTheory.EffectiveVojta.SolverTheorems

/-!
# Verbatim OpenAI `openai/math` specifications, kernel-checked against the compiled library

`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.

The first version of this module (commit `1fe4c30`) re-declared, verbatim, every definition
that the `ComparatorChallenges` statements depend on (`tupleHeight`, `radical`, `charge`,
`Problem`, `Input`, …) inside the `OAI.*` namespaces. Now that the compiled `OAI` library is
linked through `lakefile.toml`, those re-declarations clash with the library's own constants
(`environment already contains 'OAI.NumberTheory.Vojta.Unbounded.tupleHeight'`) and the two
cannot be imported together.

This module therefore imports the compiled `OAI` modules and states each challenge statement
verbatim as a `Prop` over **OAI's own** definitions:

1. `SharpHigherAbcSpec` — the verbatim type of
   `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
   (`ComparatorChallenges/SharpHigherABC.lean`).
2. `CoverageSpec`, `SolveCorrectSpec`, `PrescribedCorrectSpec` — the verbatim types of
   `OAI.NumberTheory.EffectiveVojta.Solvers.{coverage, solve_correct, prescribed_correct}`
   (`ComparatorChallenges/EffectiveVojta.lean`).

Each spec is then *inhabited by the compiled OAI theorem itself* (`… := OAI.…`), so the Lean
kernel certifies that the verbatim statement is definitionally the statement OAI proved.
-/

set_option autoImplicit false

namespace AllFieldsH10.OAI_VerbatimSpecs

/-! ## Sharp Higher ABC (verbatim from `ComparatorChallenges/SharpHigherABC.lean`) -/

section SharpHigherAbc

open NumberField IsDedekindDomain OAI.NumberTheory.Vojta.Unbounded

/-- Verbatim specification of `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`
(Theorem B) from `openai/math@0a7d702b` (`ComparatorChallenges/SharpHigherABC.lean`). -/
def SharpHigherAbcSpec : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

/-- The verbatim statement is (definitionally) the statement OAI proved. -/
theorem sharpHigherAbcSpec_holds : SharpHigherAbcSpec :=
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

end SharpHigherAbc

/-! ## Effective Vojta: coverage and uniform solvers
(verbatim from `ComparatorChallenges/EffectiveVojta.lean`) -/

section EffectiveVojta

/- The challenge file states these inside `namespace OAI.NumberTheory.EffectiveVojta.Solvers`,
  where `Problem` means `Solvers.Problem`; here that resolution is written out explicitly. -/

open OAI.NumberTheory.EffectiveVojta

/-- Verbatim specification of `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`. -/
def CoverageSpec : Prop :=
  ∀ (P : Solvers.Problem), ∃ α u, P.Encoded α u

-- The standard Primcodable instance on Input is large (nested products/lists).
set_option synthInstance.maxSize 1000

/-- Verbatim specification of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`. -/
def SolveCorrectSpec : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

/-- Verbatim specification of `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct`. -/
def PrescribedCorrectSpec : Prop :=
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C

theorem coverageSpec_holds : CoverageSpec :=
  OAI.NumberTheory.EffectiveVojta.Solvers.coverage

theorem solveCorrectSpec_holds : SolveCorrectSpec :=
  OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct

theorem prescribedCorrectSpec_holds : PrescribedCorrectSpec :=
  OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct

end EffectiveVojta

end AllFieldsH10.OAI_VerbatimSpecs

/-! ## Convenient aliases in `AllFieldsH10` -/

namespace AllFieldsH10

/-- Alias for the verbatim `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` type. -/
abbrev SharpHigherAbcSpec : Prop := OAI_VerbatimSpecs.SharpHigherAbcSpec

/-- Alias for the verbatim `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct` type. -/
abbrev EffectiveVojtaSolveCorrectSpec : Prop := OAI_VerbatimSpecs.SolveCorrectSpec

/-- Alias for the verbatim `OAI.NumberTheory.EffectiveVojta.Solvers.coverage` type. -/
abbrev EffectiveVojtaCoverageSpec : Prop := OAI_VerbatimSpecs.CoverageSpec

/-- Alias for the verbatim `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` type. -/
abbrev EffectiveVojtaPrescribedCorrectSpec : Prop := OAI_VerbatimSpecs.PrescribedCorrectSpec

end AllFieldsH10
