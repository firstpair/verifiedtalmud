import VerifiedTalmud.Catalog
/-! 3b:8–9. The challenge moves from the exemption for two alike to a specific disproportion. Model the proposed alternatives of general robustness and weakness as affecting both eyes in the same direction. Restrict the sample to large and small. A pair escapes the uniform explanations exactly when the two sizes differ. Thus the observations need not settle which category of blemish is intended. -/
namespace Talmud.UnequalEyesAndGeneralCondition
open Catalog

def paragraph8 : List String := ["אחת", "גדולה", "ואחת", "קטנה", "מאי", "טעמא", "אי", "משום", "שינוי", "אפילו", "שתיהן", "גדולות", "שתיהן", "קטנות", "נמי", "אלא", "לאו", "משום", "דהוה", "ליה", "שרוע"]
def paragraph9 : List String := ["לא", "לעולם", "אימא", "לך", "משום", "שינוי", "שינוי", "הוי", "מומא", "ודקא", "קשיא", "לך", "אפילו", "שתיהן", "גדולות", "שתיהן", "קטנות", "התם", "אי", "מחמת", "בריותא", "יתירא", "תרווייהו", "בעי", "למיברא", "אי", "מחמת", "כחישותא", "יתירא", "תרווייהו", "בעי", "מיכחש"]

def words : List String := paragraph8 ++ paragraph9
inductive Size where
  | large | small
  deriving DecidableEq
def ordinary (robust : Bool) : Size := if robust then .large else .small
def explained (a b : Size) (robust : Bool) := a == ordinary robust && b == ordinary robust

theorem textualCase (strong : Bool) :
    ((words.drop 0).take 4 = ["אחת", "גדולה", "ואחת", "קטנה"] ∧
     (words.drop 9).take 6 = ["אפילו", "שתיהן", "גדולות", "שתיהן", "קטנות", "נמי"] ∧
     (words.drop 15).take 6 = ["אלא", "לאו", "משום", "דהוה", "ליה", "שרוע"]) ∧
    (explained .large .small strong = false ∧ explained .small .large strong = false) := by
  refine ⟨by decide, ?_⟩
  cases strong <;> decide

theorem consequence (a b : Size) :
    ((words.drop 27).take 3 = ["שינוי", "הוי", "מומא"] ∧
     (words.drop 40).take 6 = ["מחמת", "בריותא", "יתירא", "תרווייהו", "בעי", "למיברא"] ∧
     (words.drop 47).take 6 = ["מחמת", "כחישותא", "יתירא", "תרווייהו", "בעי", "מיכחש"]) ∧
    ((explained a b true = false ∧ explained a b false = false) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnequalEyesAndGeneralCondition
