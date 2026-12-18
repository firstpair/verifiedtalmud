import VerifiedTalmud.Catalog
/-! 42b:1. The flag says whether the stage concerns the heifer itself. Casting the cedar. -/
namespace Talmud.CedarNotTheHeiferItself
open Catalog

def words : List String := ["(במדבר", "יט,", "ט)", "למשמרת", "למי", "נדה", "כתיב", "אלא", "למעוטי", "השלכת", "עץ", "ארז", "ואזוב", "ושני", "תולעת", "דלאו", "גופה", "דפרה", "נינהו"]

abbrev attention3192 (heiferItself : Bool) : Bool := heiferItself

theorem textualCase  :
    ((words.drop 3).take 4 = ["למשמרת", "למי", "נדה", "כתיב"]) ∧
    (attention3192 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 12 = ["אלא", "למעוטי", "השלכת", "עץ", "ארז", "ואזוב", "ושני", "תולעת", "דלאו", "גופה", "דפרה", "נינהו"]) ∧
    (attention3192 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CedarNotTheHeiferItself
