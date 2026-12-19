import VerifiedTalmud.Catalog
/-! 72a:1–2. Yes. Not an agent. -/
namespace Talmud.GentileNotAnAgent
open Catalog

def paragraph1 : List String := ["אית", "ליה", "זכיה", "מדרבנן", "הכא", "נמי", "לא", "שנא"]
def paragraph2 : List String := ["ולא", "היא", "ישראל", "אתי", "לכלל", "שליחות", "עכו\"ם", "לא", "אתי", "לכלל", "שליחות"]

def words : List String := paragraph1 ++ paragraph2
abbrev agent3858 (jew : Bool) : Bool := jew

theorem textualCase  :
    ((words.drop 0).take 4 = ["אית", "ליה", "זכיה", "מדרבנן"]) ∧
    (agent3858 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["ישראל", "אתי", "לכלל", "שליחות", "עכו\"ם", "לא", "אתי", "לכלל", "שליחות"]) ∧
    (agent3858 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileNotAnAgent
