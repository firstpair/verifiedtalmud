import VerifiedTalmud.Catalog
/-! 38b:9–10. Express the claim in perutot as s for the silver and p for the peruta. Assume the standard value of one hundred dinars to the maneh, which the paragraph does not state. -/
namespace Talmud.PartialAdmissionAmounts
open Catalog

def paragraph9 : List String := ["כיצד", "שתי", "כסף", "לי", "בידך", "אין", "לך", "בידי", "אלא", "פרוטה", "פטור", "שתי", "כסף", "ופרוטה", "לי", "בידך", "אין", "לך", "בידי", "אלא", "פרוטה", "חייב"]
def paragraph10 : List String := ["מנה", "לי", "בידך", "אין", "לך", "בידי", "פטור", "מנה", "לי", "בידך", "אין", "לך", "בידי", "אלא", "חמשים", "דינר", "חייב"]

def words : List String := paragraph9 ++ paragraph10


theorem textualCase (c s p a : Nat) :
    ((words.drop 11).take 11 = ["שתי", "כסף", "ופרוטה", "לי", "בידך", "אין", "לך", "בידי", "אלא", "פרוטה", "חייב"]) ∧
    (c = s + p → a = p → c - a = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m a : Nat) :
    ((words.drop 29).take 10 = ["מנה", "לי", "בידך", "אין", "לך", "בידי", "אלא", "חמשים", "דינר", "חייב"]) ∧
    (m = 100 → a = 50 → m - a = 50 ∧ 2 * a = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PartialAdmissionAmounts
