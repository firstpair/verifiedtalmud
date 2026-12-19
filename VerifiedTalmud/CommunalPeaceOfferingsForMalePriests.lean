import VerifiedTalmud.Catalog
/-! 55a:4. Male priests. Same. -/
namespace Talmud.CommunalPeaceOfferingsForMalePriests
open Catalog

def words : List String := ["אלא", "היקשא", "קמא", "למאי", "אתא", "כי", "חטאת", "מה", "חטאת", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה", "אף", "זבחי", "שלמי", "צבור", "לזכרי", "כהונה"]

abbrev malePriests4030 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 9 = ["כי", "חטאת", "מה", "חטאת", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה"]) ∧
    (malePriests4030 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["אף", "זבחי", "שלמי", "צבור", "לזכרי", "כהונה"]) ∧
    (malePriests4030 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommunalPeaceOfferingsForMalePriests
