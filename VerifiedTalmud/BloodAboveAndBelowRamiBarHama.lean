import VerifiedTalmud.Catalog
/-! 52b:2–3. The first flag marks blood placed above the red line, the second an offering whose blood belongs above. A sin offering whose blood belongs above atones only if placed above. If one placed it with a single placement he has atoned. -/
namespace Talmud.BloodAboveAndBelowRamiBarHama
open Catalog

def paragraph2 : List String := ["אמר", "רמי", "בר", "חמא", "האי", "תנא", "סבר", "שירים", "מעכבי", "דתניא", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "אותה", "שניתן", "דמה", "למעלה", "ולא", "אותה", "שניתן", "דמה", "למטה"]
def paragraph3 : List String := ["אמרת", "וכי", "מאין", "באתה", "מכלל", "שנאמר", "(דברים", "יב,", "כז)", "ודם", "זבחיך", "ישפך", "על", "מזבח", "וגו'", "למדנו", "לניתנין", "במתן", "ארבע", "שאם", "נתנן", "במתנה", "אחת", "כיפר", "יכול", "אף", "הניתנין", "למעלה", "שנתנן", "למטה", "כיפר"]

def words : List String := paragraph2 ++ paragraph3
abbrev atones (placedAbove requiredAbove : Bool) : Bool := placedAbove || !requiredAbove
abbrev oneSuffices (placements required : Nat) : Bool := 1 ≤ placements && placements ≤ required

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 16).take 9 = ["אותה", "שניתן", "דמה", "למעלה", "ולא", "אותה", "שניתן", "דמה", "למטה"]) ∧
    (atones false true = false ∧ atones true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 40).take 9 = ["למדנו", "לניתנין", "במתן", "ארבע", "שאם", "נתנן", "במתנה", "אחת", "כיפר"]) ∧
    (oneSuffices 1 4 = true ∧ oneSuffices 0 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodAboveAndBelowRamiBarHama
