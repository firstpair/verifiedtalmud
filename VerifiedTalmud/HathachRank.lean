import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 15a:11. Rav reads Hathach as demotion, Samuel invokes decisive authority over royal business.
MODEL: Compare the two explanations as evidence tests. Larger ranks mean higher office. Formal rank and decisional power are independent dimensions.
-/
namespace Talmud.HathachRank
open Catalog

def test (v : Person) (former current : Nat) (allDecisions : Prop) := v=«rav» ∧ current<former ∨ v=«shmuel-(amora)» ∧ allDecisions

theorem criterion (f c : Nat) (a : Prop) :
    test «rav» f c a ∧ test «shmuel-(amora)» f c a ↔ c<f ∧ a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (f c : Nat) (a : Prop) :
    ¬test «rav» f c a ∧ test «shmuel-(amora)» f c a ↔ f≤c ∧ a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.HathachRank
