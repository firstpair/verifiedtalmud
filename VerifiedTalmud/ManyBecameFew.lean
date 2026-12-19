import VerifiedTalmud.Catalog
/-! 140a:2. Heirs acquired. Removed. -/
namespace Talmud.ManyBecameFew
open Catalog

def words : List String := ["פשיטא", "מרובין", "ונתמעטו", "כבר", "זכו", "בהן", "יורשין", "מועטין", "ונתרבו", "מאי", "ברשות", "יורשין", "קיימי", "הלכך", "ברשות", "יורשין", "שבוח", "או", "דלמא", "סלוקי", "מסלקי", "יורשין", "מהכא"]

abbrev resolved5547 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 6 = ["מרובין", "ונתמעטו", "כבר", "זכו", "בהן", "יורשין"]) ∧
    (resolved5547 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["או", "דלמא", "סלוקי", "מסלקי", "יורשין", "מהכא"]) ∧
    (resolved5547 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManyBecameFew
