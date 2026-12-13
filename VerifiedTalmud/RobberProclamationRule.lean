import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 26b:16-17. Pappa bar Samuel considers validating a deed absent proclamation. Rava distinguishes a Torah disqualification from a rabbinic one.
MODEL: Compare that proposal with Rava’s answer for witnesses otherwise covered by one of the two categories.
-/
namespace Talmud.RobberProclamationRule
open Catalog

def test (v : Person) (torah announced : Prop) := announced ∧ (v=«rav-pappa-b-shmuel» ∨ v=«rava») ∨ v=«rava» ∧ torah

theorem criterion (t a : Prop) :
    test «rava» t a ∧ ¬test «rav-pappa-b-shmuel» t a ↔ t ∧ ¬a := by
  simp [test,«rav-pappa-b-shmuel»,«rava»] at * <;> grind

theorem boundary (t a : Prop) :
    ¬test «rava» t a ∧ test «rava» t True ↔ ¬t ∧ ¬a := by
  simp [test,«rav-pappa-b-shmuel»,«rava»] at * <;> grind

end Talmud.RobberProclamationRule
