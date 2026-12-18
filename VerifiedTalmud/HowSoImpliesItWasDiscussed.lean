import VerifiedTalmud.Catalog
/-! 16a:6. The flag says whether the case was discussed earlier. “How so” would make no sense. -/
namespace Talmud.HowSoImpliesItWasDiscussed
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "הא", "קתני", "לקמן", "שור", "המזיק", "ברשות", "הניזק", "כיצד", "אי", "אמרת", "בשלמא", "איירי", "בה", "משום", "הכי", "קתני", "כיצד", "אלא", "אי", "אמרת", "לא", "איירי", "בה", "מאי", "כיצד"]

abbrev explains3071 (discussed : Bool) : Bool := discussed

theorem textualCase  :
    ((words.drop 3).take 8 = ["הא", "קתני", "לקמן", "שור", "המזיק", "ברשות", "הניזק", "כיצד"]) ∧
    (explains3071 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["אלא", "אי", "אמרת", "לא", "איירי", "בה", "מאי", "כיצד"]) ∧
    (explains3071 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowSoImpliesItWasDiscussed
