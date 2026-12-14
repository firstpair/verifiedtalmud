import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 5b:5-6. The inquiry branches between Rabbi Shimon and Rabbi Yehuda on an unintended opening.
MODEL: Only the incidental branch is modeled. Test clearance of the intent and constructive effect objections without deciding the latter.
-/
namespace Talmud.IncidentalOpeningInquiry
open Catalog

def test (v : Person) (i c : Prop) := i ∧ (v=«shimon-bar-yochai» ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬c)

theorem criterion (i c : Prop) :
    (test «shimon-bar-yochai» i c ∧ ¬test «rabbi-yehudah-b-ilai» i c) ↔ i ∧ c := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i c : Prop) :
    (test «rabbi-yehudah-b-ilai» i c ∨ test «rabbi-yehudah-b-ilai» i (¬c)) ∧ ¬(test «rabbi-yehudah-b-ilai» i c ∧ test «rabbi-yehudah-b-ilai» i (¬c)) ↔ test «shimon-bar-yochai» i c := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.IncidentalOpeningInquiry
