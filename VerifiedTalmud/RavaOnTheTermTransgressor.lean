import VerifiedTalmud.Catalog
/-! 40a:10. Violation of a rabbinic decree supplies the stated ground regardless of whether a severe Torah violation is also present. The model gives no converse. The final word asks whose view this follows. The paragraph ends with that question. -/
namespace Talmud.RavaOnTheTermTransgressor
open Catalog

def words : List String := ["אמר", "רבא", "האי", "מאן", "דעבר", "אדרבנן", "שרי", "למיקרי", "ליה", "עבריינא", "כמאן"]

abbrev sufficientGround (violatedDecree : Bool) (_severeTorahViolation : Bool) := violatedDecree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["האי", "מאן", "דעבר", "אדרבנן", "שרי", "למיקרי", "ליה", "עבריינא"]) ∧
    (sufficientGround true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 2 = ["עבריינא", "כמאן"]) ∧
    ((words.reverse.take 2).reverse = ["עבריינא","כמאן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnTheTermTransgressor
