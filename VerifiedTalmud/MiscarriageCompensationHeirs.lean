import VerifiedTalmud.Catalog
/-! 49a:17–18. The flag says whether the injury was in the convert’s lifetime. Injured in his lifetime, then he died. -/
namespace Talmud.MiscarriageCompensationHeirs
open Catalog

def paragraph17 : List String := ["מיתיבי", "הכה", "את", "האשה", "ויצאו", "ילדיה", "נותן", "נזק", "וצער", "לאשה", "ודמי", "ולדות", "לבעל", "אין", "הבעל", "נותן", "ליורשיו", "אין", "האשה", "נותן", "ליורשיה", "היתה", "שפחה", "ונשתחררה", "או", "גיורת", "זכה"]
def paragraph18 : List String := ["אמרי", "ומי", "עדיפא", "ממתניתין", "דאוקימנא", "שחבל", "בה", "בחיי", "הגר", "ומת", "הגר", "הכא", "נמי", "שחבל", "בה", "בחיי", "הגר", "ומת", "הגר", "ואיבעית", "אימא", "לאחר", "מיתת", "הגר"]

def words : List String := paragraph17 ++ paragraph18
abbrev heirsCollect2662 (beforeDeath : Bool) : Bool := beforeDeath

theorem textualCase  :
    ((words.drop 1).take 12 = ["הכה", "את", "האשה", "ויצאו", "ילדיה", "נותן", "נזק", "וצער", "לאשה", "ודמי", "ולדות", "לבעל"]) ∧
    (heirsCollect2662 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 8 = ["הכא", "נמי", "שחבל", "בה", "בחיי", "הגר", "ומת", "הגר"]) ∧
    (heirsCollect2662 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiscarriageCompensationHeirs
