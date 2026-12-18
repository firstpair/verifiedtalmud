import VerifiedTalmud.Catalog
/-! 101a:4. The flag says whether it is raised. No. -/
namespace Talmud.DraggingDoorRaisedAHair
open Catalog

def words : List String := ["מיתיבי", "דלת", "הנגררת", "ומחצלת", "הנגררת", "וקנקן", "הנגרר", "בזמן", "שקשורין", "ותלויין", "וגבוהים", "מן", "הארץ", "אפילו", "מלא", "נימא", "נועלין", "בהן", "ואם", "לאו", "אין", "נועלין", "בהן"]

abbrev mayClose3082 (raised : Bool) : Bool := raised

theorem textualCase  :
    ((words.drop 1).take 9 = ["דלת", "הנגררת", "ומחצלת", "הנגררת", "וקנקן", "הנגרר", "בזמן", "שקשורין", "ותלויין"]) ∧
    (mayClose3082 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["ואם", "לאו", "אין", "נועלין", "בהן"]) ∧
    (mayClose3082 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DraggingDoorRaisedAHair
