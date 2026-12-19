import VerifiedTalmud.Catalog
/-! 15a:9. Asked. Dies. -/
namespace Talmud.WhoSaysCommunalDies
open Catalog

def words : List String := ["ומי", "איכא", "למאן", "דאמר", "חטאה", "ציבור", "שכפרו", "בעלים", "מתה"]

abbrev dies4237 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומי", "איכא", "למאן", "דאמר"]) ∧
    (dies4237 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["חטאה", "ציבור", "שכפרו", "בעלים", "מתה"]) ∧
    (dies4237 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoSaysCommunalDies
