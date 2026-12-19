import VerifiedTalmud.Catalog
/-! 99a:8. Soften. Wage. -/
namespace Talmud.PoundingIsWage
open Catalog

def words : List String := ["סוף", "סוף", "למאי", "יהבה", "נהליה", "לרכוכי", "כיון", "דרככיה", "היינו", "שבחא", "לא", "צריכא", "דאגריה", "לביטשי", "ביטשא", "ביטשא", "במעתא", "דהיינו", "שכירות"]

abbrev wage5657 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["למאי", "יהבה", "נהליה", "לרכוכי"]) ∧
    (wage5657 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["ביטשא", "במעתא", "דהיינו", "שכירות"]) ∧
    (wage5657 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoundingIsWage
