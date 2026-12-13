import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 14a:6-8. Rava contrasts Rabban Gamliel’s reliance on a definite claim with Rabbi Yehoshua’s distinction between single and double doubt.
MODEL: Compare the reasoning in these two cases. Crossed inputs are hypothetical tests, not new rulings.
-/
namespace Talmud.DoubtDimensions
open Catalog

def test (v : Person) (definite double : Prop) := if v=«rabban-gamliel» then definite else double

theorem conflict (d b : Prop) :
    ¬(test «rabban-gamliel» d b ↔ test «rabbi-yehoshua-b-hananyah» d b) ↔ ¬(d ↔ b) := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem exchange (d b : Prop) (h : test «rabban-gamliel» d b) (k : ¬test «rabbi-yehoshua-b-hananyah» d b) :
    test «rabbi-yehoshua-b-hananyah» b d ∧ ¬test «rabban-gamliel» b d := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.DoubtDimensions
