import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 30b:11. The earlier expansion adds sea and caravan travelers to the original emergency. Rabbi Shimon Shezuri also includes a dangerously ill person.
MODEL: Test implied delivery from a writing instruction for the listed cases only. Group both forms of travel.
-/
namespace Talmud.DeliveryAuthorization
open Catalog

def test (v : Person) (original travel danger extension : Prop) := v=«rabbi-shimon-shezuri» ∧ (original ∨ travel ∨ extension ∧ danger)

theorem criterion (o t d : Prop) :
    test «rabbi-shimon-shezuri» o t d True ∧ ¬test «rabbi-shimon-shezuri» o t d False ↔ d ∧ ¬o ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (o t d : Prop) :
    test «rabbi-shimon-shezuri» o t d True ↔ test «rabbi-shimon-shezuri» o (t ∨ d) False False := by
  simp [test] at * <;> grind

end Talmud.DeliveryAuthorization
