import VerifiedTalmud.Catalog
/-! 39b:1–2. If he says: I am forbidden to you and you to me by ḥerem, both are forbidden to benefit from each other. The flags mark the two halves of the vow. Items of those who came up from Babylonia (the Temple Mount, the chambers, the courtyards and a cistern in the middle of the road: four) stay permitted; items of that town (the street, the synagogue and the bathhouse: three) are forbidden. -/
namespace Talmud.HeremBetweenTwoAndPublicPlaces
open Catalog

def paragraph1 : List String := ["הרי", "אתה", "עלי", "חרם", "הנודר", "אסור", "הריני", "עליך", "ואתה", "עלי", "שניהם", "אסורים", "זה", "בזה", "ומותרין", "בשל", "עולי", "בבל", "ואסורין", "בשל", "אותה", "העיר"]
def paragraph2 : List String := ["ואלו", "הן", "דברים", "של", "עולי", "בבל", "הר", "הבית", "הלשכות", "והעזרות", "ובור", "של", "אמצע", "הדרך", "ואלו", "הן", "של", "אותה", "העיר", "הרחוב", "ובית", "הכנסת", "ובית", "המרחץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev bothForbidden (iToYou youToMe : Bool) : Bool := iToYou && youToMe
abbrev permittedPlace (ofReturnees : Bool) (ofTown : Bool) : Bool := ofReturnees && !ofTown

theorem textualCase (a : Bool) :
    ((words.drop 6).take 8 = ["הריני", "עליך", "ואתה", "עלי", "שניהם", "אסורים", "זה", "בזה"]) ∧
    (bothForbidden true true = true ∧ bothForbidden a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 28).take 8 = ["הר", "הבית", "הלשכות", "והעזרות", "ובור", "של", "אמצע", "הדרך"]) ∧
    (permittedPlace true false = true ∧ permittedPlace false true = false ∧ [1, 2, 3, 4].length + [1, 2, 3].length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeremBetweenTwoAndPublicPlaces
