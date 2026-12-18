import VerifiedTalmud.Catalog
/-! 105a:1. The final words. Ben Nanas. -/
namespace Talmud.MeasuredWithARopeNullifies
open Catalog

def words : List String := ["בטל", "מדה", "בחבל", "הן", "חסר", "הן", "יתר", "דברי", "בן", "ננס:"]

abbrev exact3063 (lastWords : String) : Bool := lastWords == "rope"

theorem textualCase  :
    ((words.drop 0).take 3 = ["בטל", "מדה", "בחבל"]) ∧
    (exact3063 "rope" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["הן", "חסר", "הן", "יתר", "דברי", "בן", "ננס:"]) ∧
    (exact3063 "more or less" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuredWithARopeNullifies
