import VerifiedTalmud.Catalog
/-! 50b:7–8. Model an observer who transfers perceived ineffectiveness between two means of release. The second coordinate concerns acquisition. The second analogy transfers a judgment about betrothal to intercourse. Effectiveness here can be partial. -/
namespace Talmud.TwoAnalogiesAboutLevirateActs
open Catalog

def paragraph7 : List String := ["אמור", "רבנן", "גט", "ביבמה", "מהני", "משום", "דמהני", "בעלמא", "דאי", "אמרת", "לא", "מהני", "אמרי", "גט", "להוציאה", "וחליצה", "להוציאה", "ומדגט", "לא", "מהני", "חליצה", "נמי", "לא", "מהני", "ואתי", "למיבעל", "אחר", "חליצה"]
def paragraph8 : List String := ["ומאי", "טעמא", "אמור", "רבנן", "מאמר", "ביבמה", "מהני", "משום", "דמהני", "בעלמא", "דאי", "אמרת", "לא", "מהני", "אמרי", "מאמר", "לקנות", "וביאה", "לקנות", "ומדמאמר", "לא", "מהני", "ביאה", "נמי", "לא", "מהניא", "ואתי", "למיבעל", "אחר", "ביאה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mistakenDismissals (getEffective betrothalEffective : Bool) := (!getEffective, !betrothalEffective)

theorem textualCase (g m : Bool) :
    ((words.drop 13).take 4 = ["גט", "להוציאה", "וחליצה", "להוציאה"]) ∧
    ((mistakenDismissals g m).1 = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (g m : Bool) :
    ((words.drop 43).take 4 = ["מאמר", "לקנות", "וביאה", "לקנות"]) ∧
    (mistakenDismissals g m = (false,false) ↔ g = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

end Talmud.TwoAnalogiesAboutLevirateActs
