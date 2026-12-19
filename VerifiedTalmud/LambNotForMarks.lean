import VerifiedTalmud.Catalog
/-! 27a:10. Announce. Not about marks. -/
namespace Talmud.LambNotForMarks
open Catalog

def words : List String := ["אמרי", "מדקתני", "להו", "תנא", "לסימנין", "גבי", "שמלה", "דקתני", "מה", "שמלה", "מיוחדת", "שיש", "בה", "סימנין", "ויש", "לה", "תובעין", "חייב", "להכריז", "אף", "כל", "דבר", "שיש", "בו", "סימנין", "ויש", "לו", "תובעין", "חייב", "להכריז", "ש\"מ", "דשה", "לאו", "לסימנין", "הוא", "דאתא:"]

abbrev forMarks4041 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 11 = ["מה", "שמלה", "מיוחדת", "שיש", "בה", "סימנין", "ויש", "לה", "תובעין", "חייב", "להכריז"]) ∧
    (forMarks4041 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 6 = ["ש\"מ", "דשה", "לאו", "לסימנין", "הוא", "דאתא:"]) ∧
    (forMarks4041 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambNotForMarks
