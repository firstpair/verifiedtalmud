import VerifiedTalmud.Catalog
/-! 19b:12–13. More uprights. Yes. -/
namespace Talmud.MoreUprights
open Catalog

def paragraph12 : List String := ["א\"ד", "א\"ל", "תניתוה", "ובלבד", "שירבה", "בפסין", "מאי", "לאו", "דמפיש", "ועביד", "פשוטין", "לא", "דמאריך", "בדיומדין"]
def paragraph13 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "ובלבד", "שירבה", "בפסין", "ש\"מ"]

def words : List String := paragraph12 ++ paragraph13
abbrev longer4014 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["ובלבד", "שירבה", "בפסין"]) ∧
    (longer4014 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["הכי", "נמי", "מסתברא"]) ∧
    (longer4014 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoreUprights
