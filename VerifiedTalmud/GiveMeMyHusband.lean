import VerifiedTalmud.Catalog
/-! 145a:10. The flag says whether it was willing. She remains permitted. -/
namespace Talmud.GiveMeMyHusband
open Catalog

def words : List String := ["במאי", "עסקינן", "אילימא", "שמתה", "מי", "אית", "לה", "כתובה", "ואלא", "שמת", "הוא", "אמאי", "מחזרת", "לו", "את", "השאר", "ונימא", "תנו", "לי", "בעלי", "ואשמח", "עמו", "ואלא", "באשת", "ישראל", "שזינתה", "ובמאי", "אי", "ברצון", "מי", "אית", "לה", "כתובה", "ואלא", "באונס", "מישרא", "שריא", "ליה"]

abbrev ketuba3067 (willing : Bool) : Bool := !willing

theorem textualCase  :
    ((words.drop 27).take 6 = ["אי", "ברצון", "מי", "אית", "לה", "כתובה"]) ∧
    (ketuba3067 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 5 = ["ואלא", "באונס", "מישרא", "שריא", "ליה"]) ∧
    (ketuba3067 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiveMeMyHusband
