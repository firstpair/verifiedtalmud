import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 112b:2. Rav Aha challenges Shmuel’s distinction between collection and the bread case.
MODEL: Separate ordinary discharge from an additional pressure-dependent release, testing only whether either route is operative.
-/
namespace Talmud.PressureReleaseDistinction
open Catalog

def test (v w : Person) (o p z : Prop) := v=«rav-aha-b-rav-iqa» ∧ w=«shmuel-(amora)» ∧ (o ∨ (p ∧ z))

theorem criterion (o z : Prop) :
    test «rav-aha-b-rav-iqa» «shmuel-(amora)» o True z ∧ ¬test «rav-aha-b-rav-iqa» «shmuel-(amora)» o False z ↔ ¬o ∧ z := by
  simp [test,«rav-aha-b-rav-iqa»,«shmuel-(amora)»] at * <;> grind

theorem boundary (o p : Prop) :
    (test «rav-aha-b-rav-iqa» «shmuel-(amora)» o p True ↔ test «rav-aha-b-rav-iqa» «shmuel-(amora)» o p False) ↔ o ∨ ¬p := by
  simp [test,«rav-aha-b-rav-iqa»,«shmuel-(amora)»] at * <;> grind

end Talmud.PressureReleaseDistinction
