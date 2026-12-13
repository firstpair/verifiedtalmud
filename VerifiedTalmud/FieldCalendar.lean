import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:1:4. Shimon's objection to individual moisture reports and his two festival limits. Compare the attribution to Meir of the moisture test at 2:1:2.
MODEL: Compare last allowed days on a common discrete calendar. The date assigned to a moisture report is a parameter.
-/
namespace Talmud.FieldCalendar
open Catalog

def allowed (v : Person) (trees : Bool) (passover weeks localEnd day : Nat) :=
  day ≤ (if v = «shimon-bar-yochai» then (if trees then weeks else passover) else localEnd)

theorem reports (p w a b : Nat) :
    (∀ d, allowed «rabbi-meir» false p w a d ↔ allowed «rabbi-meir» false p w b d)
      ↔ a = b := by
  simp [allowed, «rabbi-meir», «shimon-bar-yochai»]
  constructor
  · intro h; have u := h a; have v := h b; omega
  · intro h; simp [h]

theorem invariantReport (p w a b d : Nat) (t : Bool) :
    allowed «shimon-bar-yochai» t p w a d ↔ allowed «shimon-bar-yochai» t p w b d := by
  simp [allowed]

theorem fieldGap (p w a d : Nat) :
    (allowed «shimon-bar-yochai» true p w a d ∧ ¬ allowed «shimon-bar-yochai» false p w a d)
      ↔ p < d ∧ d ≤ w := by
  simp [allowed]; omega

end Talmud.FieldCalendar
