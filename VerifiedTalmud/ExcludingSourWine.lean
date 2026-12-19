import VerifiedTalmud.Catalog
/-! 97b:5. Asked. Disputed. -/
namespace Talmud.ExcludingSourWine
open Catalog

def words : List String := ["למעוטי", "מאי", "אי", "למעוטי", "קוסס", "פלוגתא", "דר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "היא"]

abbrev asked4036 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["למעוטי", "מאי"]) ∧
    (asked4036 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אי", "למעוטי", "קוסס"]) ∧
    (asked4036 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcludingSourWine
