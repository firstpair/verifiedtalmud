import VerifiedTalmud.Catalog
/-! 70b:9. Take communal status as the premise of the question. The Rabbis’ reported denial concerns overriding Shabbat. Test an unspecified additional condition without supplying an answer absent from the paragraph. -/
namespace Talmud.TheCommunalOfferingChallenge
open Catalog

def words : List String := ["ורבנן", "מ\"ט", "לא", "דחי", "שבת", "הא", "ודאי", "קרבן", "ציבור", "הוא"]

abbrev principle (communal overrides : Bool) := communal = true → overrides = true

theorem textualCase (o : Bool) :
    ((words.drop 2).take 8 = ["לא", "דחי", "שבת", "הא", "ודאי", "קרבן", "ציבור", "הוא"]) ∧
    (principle true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    ((words.drop 0).take 5 = ["ורבנן", "מ\"ט", "לא", "דחי", "שבת"]) ∧
    (principle (true && c) false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheCommunalOfferingChallenge
