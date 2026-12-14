import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 58a:3-6. Rabbah reconciles Rabbi Shimon’s reports through discovery of a preexisting disqualification.
MODEL: Test only availability of benefit in the specified courtyard category. Prior knowledge and later discovery are alternative evidence of the same defect.
-/
namespace Talmud.CourtyardTereifaQualification
open Catalog

def test (v w : Person) (k d b : Prop) := v=«rabbah-b-nachmani» ∧ w=«shimon-bar-yochai» ∧ ((b ↔ k ∨ d))

theorem criterion (d b : Prop) :
    test «rabbah-b-nachmani» «shimon-bar-yochai» False d b ∧ test «rabbah-b-nachmani» «shimon-bar-yochai» True False b ↔ d ∧ b := by
  simp [test,«rabbah-b-nachmani»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (k b : Prop) :
    test «rabbah-b-nachmani» «shimon-bar-yochai» k False b ∧ test «rabbah-b-nachmani» «shimon-bar-yochai» k True b ↔ k ∧ b := by
  simp [test,«rabbah-b-nachmani»,«shimon-bar-yochai»] at * <;> grind

end Talmud.CourtyardTereifaQualification
