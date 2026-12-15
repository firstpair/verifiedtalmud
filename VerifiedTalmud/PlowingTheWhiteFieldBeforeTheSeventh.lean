import VerifiedTalmud.Catalog
/-! 3b:6. Until the moisture from the rains is gone. The two conditions are read jointly, as the English does (“until … and so long as”). The first flag marks moisture remaining, the second people still plowing. So long as people plow to plant cucumbers and gourds. -/
namespace Talmud.PlowingTheWhiteFieldBeforeTheSeventh
open Catalog

def words : List String := ["ועד", "מתי", "חורשין", "שדה", "הלבן", "ערב", "שביעית", "משתכלה", "הלחה", "וכל", "זמן", "שבני", "אדם", "חורשים", "ליטע", "מקשאות", "ומדלעות"]

abbrev mayPlow (moistureLeft othersPlowing : Bool) : Bool := moistureLeft && othersPlowing

theorem textualCase  :
    ((words.drop 7).take 2 = ["משתכלה", "הלחה"]) ∧
    (mayPlow false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 9).take 8 = ["וכל", "זמן", "שבני", "אדם", "חורשים", "ליטע", "מקשאות", "ומדלעות"]) ∧
    (mayPlow true true = true ∧ mayPlow m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PlowingTheWhiteFieldBeforeTheSeventh
