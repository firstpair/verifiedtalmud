import VerifiedTalmud.Catalog
/-! 30b:7. Untithed dough is not like ḥalla. Whether one may cause impurity to produce in the Land. -/
namespace Talmud.CausingImpurityToProduce
open Catalog

def words : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "חולין", "הטבולין", "לחלה", "לא", "כחלה", "דמו", "ואין", "שני", "עושה", "שלישי", "בחולין", "והכא", "במותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "קמיפלגי"]

abbrev permitted2880 (allowCause : Bool) : Bool := allowCause

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואיבעית", "אימא", "דכולי", "עלמא"]) ∧
    (permitted2880 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["והכא", "במותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "קמיפלגי"]) ∧
    (permitted2880 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CausingImpurityToProduce
