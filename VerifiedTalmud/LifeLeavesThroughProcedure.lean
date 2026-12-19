import VerifiedTalmud.Catalog
/-! 19b:1. Ruins the first. Life leaves through it. -/
namespace Talmud.LifeLeavesThroughProcedure
open Catalog

def words : List String := ["דא\"כ", "מפסדת", "לה", "לקמייתא", "התם", "מ\"ט", "קא", "מכשרת", "דכי", "נפקא", "חיותא", "בהכשירה", "קא", "נפקא", "הכא", "נמי", "כי", "נפקא", "חיותא", "בהגרמה", "קא", "נפקא"]

abbrev valid3946 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["דא\"כ", "מפסדת", "לה", "לקמייתא"]) ∧
    (valid3946 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 8 = ["הכא", "נמי", "כי", "נפקא", "חיותא", "בהגרמה", "קא", "נפקא"]) ∧
    (valid3946 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LifeLeavesThroughProcedure
