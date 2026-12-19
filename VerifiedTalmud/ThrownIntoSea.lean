import VerifiedTalmud.Catalog
/-! 8b:5. Asked. Testing him. -/
namespace Talmud.ThrownIntoSea
open Catalog

def words : List String := ["לא", "מיבעיא", "קא", "אמר", "לא", "מיבעיא", "שדיתינהו", "קמיה", "דלא", "הוו", "קידושין", "אבל", "זרקתו", "לים", "או", "לאור", "אימא", "כיון", "דמיחייבא", "בהו", "קדושי", "קדיש", "נפשה", "והא", "דקא", "עבדא", "הכי", "סברא", "איבדקיה", "להאי", "גברא", "אי", "רתחנא", "הוא", "או", "לא", "קמ\"ל"]

abbrev betrothed4799 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 5 = ["אבל", "זרקתו", "לים", "או", "לאור"]) ∧
    (betrothed4799 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 4 = ["סברא", "איבדקיה", "להאי", "גברא"]) ∧
    (betrothed4799 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrownIntoSea
