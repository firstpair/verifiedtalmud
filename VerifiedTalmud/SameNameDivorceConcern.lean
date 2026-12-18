import VerifiedTalmud.Catalog
/-! 167b:8. The flag says whether another man has the same name. Another man’s wife. -/
namespace Talmud.SameNameDivorceConcern
open Catalog

def words : List String := ["וליחוש", "דלמא", "כתב", "גיטא", "ואזיל", "וממטי", "ליה", "לאיתתיה", "דהיאך"]

abbrev concern3068 (sameName : Bool) : Bool := sameName

theorem textualCase  :
    ((words.drop 0).take 4 = ["וליחוש", "דלמא", "כתב", "גיטא"]) ∧
    (concern3068 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["ואזיל", "וממטי", "ליה", "לאיתתיה", "דהיאך"]) ∧
    (concern3068 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SameNameDivorceConcern
