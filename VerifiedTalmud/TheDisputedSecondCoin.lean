import VerifiedTalmud.Catalog
/-! 45b:1–2. Count the contested increment only. Assume acknowledgment concerns the agreed rate, independently of payment. Assume the remaining requirements hold. Separate a rate dispute from a claim made after the due period. -/
namespace Talmud.TheDisputedSecondCoin
open Catalog

def paragraph1 : List String := ["אי", "הכי", "אפילו", "קצץ", "נמי", "אלמה", "תניא", "אומן", "אומר", "שתים", "קצצת", "לי", "והלה", "אומר", "לא", "קצצתי", "לך", "אלא", "אחת", "המוציא", "מחבירו", "עליו", "הראיה", "קציצה", "ודאי", "מידכר", "דכיר", "ליה"]
def paragraph2 : List String := ["אי", "הכי", "אפי'", "עבר", "זמנו", "נמי", "אלמה", "תניא", "עבר", "זמנו", "ולא", "נתן", "לו", "הרי", "זה", "אינו", "נשבע", "ונוטל"]

def words : List String := paragraph1 ++ paragraph2
abbrev disputed (claimed admitted : Nat) := claimed - admitted
abbrev oathRoute (rateDispute late : Bool) := !rateDispute && !late

theorem textualCase (n : Nat) :
    ((words.drop 9).take 3 = ["שתים", "קצצת", "לי"] ∧
     (words.drop 14).take 9 = ["לא", "קצצתי", "לך", "אלא", "אחת", "המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (n ≤ 2 → disputed 2 n + n = 2 ∧ disputed 2 1 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold disputed; omega

theorem consequence (r l : Bool) :
    ((words.drop 23).take 5 = ["קציצה", "ודאי", "מידכר", "דכיר", "ליה"] ∧
     (words.drop 36).take 10 = ["עבר", "זמנו", "ולא", "נתן", "לו", "הרי", "זה", "אינו", "נשבע", "ונוטל"]) ∧
    (oathRoute r l = false ↔ r = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.TheDisputedSecondCoin
