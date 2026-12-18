import VerifiedTalmud.Catalog
/-! 13b:12. The flag says whether it applies on top. Her rival is permitted. -/
namespace Talmud.RivalWhereNoMitzva
open Catalog

def words : List String := ["כיון", "דלא", "אתי", "איסור", "אשת", "אח", "וחייל", "אאיסור", "אחות", "אשה", "הויא", "לה", "צרת", "ערוה", "שלא", "במקום", "מצוה", "ושריא:"]

abbrev permitted3042 (prohibitionApplies : Bool) : Bool := !prohibitionApplies

theorem textualCase  :
    ((words.drop 0).take 10 = ["כיון", "דלא", "אתי", "איסור", "אשת", "אח", "וחייל", "אאיסור", "אחות", "אשה"]) ∧
    (permitted3042 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["הויא", "לה", "צרת", "ערוה", "שלא", "במקום", "מצוה", "ושריא:"]) ∧
    (permitted3042 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RivalWhereNoMitzva
