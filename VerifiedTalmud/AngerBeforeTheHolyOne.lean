import VerifiedTalmud.Catalog
/-! 7a:6. The flag records the question. Before the Holy One. -/
namespace Talmud.AngerBeforeTheHolyOne
open Catalog

def words : List String := ["ומי", "איכא", "רתחא", "קמיה", "דקודשא", "בריך", "הוא"]

abbrev asked2498 (anger : Bool) : Bool := anger

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומי", "איכא", "רתחא"]) ∧
    (asked2498 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["קמיה", "דקודשא", "בריך", "הוא"]) ∧
    (asked2498 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AngerBeforeTheHolyOne
