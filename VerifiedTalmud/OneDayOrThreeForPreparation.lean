import VerifiedTalmud.Catalog
/-! 5b:5. Read the three preceding days as the interval being challenged. The response in 5b:8 distinguishes preparation for the festival offering from preparation of a meal. Use the one-day and three-day thresholds of this first answer. The subsequent question about Passover involves different inspection requirements. -/
namespace Talmud.OneDayOrThreeForPreparation
open Catalog

def words : List String := ["ג'", "ימים", "אסור", "לשאת", "ולתת", "עמהם", "וכו':", "ומי", "בעינן", "כולי", "האי"]

def context5bp8 : List String := ["התם", "דלאכילה", "סגיא", "בחד", "יומא", "הכא", "דלהקרבה", "בעינן", "תלתא", "יומי", "ולהקרבה", "סגי", "בתלתא", "יומי", "והתנן", "שואלין", "בהלכות", "הפסח", "קודם", "הפסח", "שלשים", "יום", "רשב\"ג", "אומר", "שתי", "שבתות"]
def daysNeeded (sacrifice : Bool) : Nat := if sacrifice then 3 else 1

theorem textualCase  :
    ((words.drop 0).take 6 = ["ג'", "ימים", "אסור", "לשאת", "ולתת", "עמהם"]) ∧
    ((context5bp8.drop 0).take 10 = ["התם", "דלאכילה", "סגיא", "בחד", "יומא", "הכא", "דלהקרבה", "בעינן", "תלתא", "יומי"] ∧ (daysNeeded true = daysNeeded false + 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 7).take 4 = ["ומי", "בעינן", "כולי", "האי"]) ∧
    ((context5bp8.drop 0).take 10 = ["התם", "דלאכילה", "סגיא", "בחד", "יומא", "הכא", "דלהקרבה", "בעינן", "תלתא", "יומי"] ∧ ((daysNeeded false ≤ n ∧ n < daysNeeded true) ↔ n = 1 ∨ n = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [daysNeeded]
  omega

end Talmud.OneDayOrThreeForPreparation
