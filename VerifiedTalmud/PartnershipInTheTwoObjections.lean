import VerifiedTalmud.Catalog
/-! 41a:1–3. Track only the two stated ways of answering the objection about another person’s property. False outside partnership means that this particular answer supplies no conclusion of liability. -/
namespace Talmud.PartnershipInTheTwoObjections
open Catalog

def paragraph1 : List String := ["אבל", "זבח", "לא", "ואי", "אין", "אדם", "אוסר", "דבר", "שאינו", "שלו", "מאי", "אריא", "חטאת", "העוף", "אפי'", "חטאת", "בהמה", "נמי", "כיון", "דקניא", "ליה", "לכפרה", "כדידיה", "דמיא"]
def paragraph2 : List String := ["ת\"ש", "ב'", "אוחזין", "בסכין", "ושוחטין", "אחד", "לשום", "אחד", "מכל", "אלו", "ואחד", "לשום", "דבר", "כשר", "שחיטתו", "פסולה", "הכא", "במאי", "עסקינן", "דאית", "ליה", "שותפות", "בגוה"]
def paragraph3 : List String := ["ת\"ש", "המטמא", "והמדמע", "והמנסך", "בשוגג", "פטור", "במזיד", "חייב", "הכא", "נמי", "דאית", "ליה", "שותפות", "בגוה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev interest (atonement partner : Bool) := atonement || partner
abbrev liable (partner deliberate : Bool) := partner && deliberate

theorem textualCase (a p : Bool) :
    ((words.drop 18).take 6 = ["כיון", "דקניא", "ליה", "לכפרה", "כדידיה", "דמיא"] ∧
     (words.drop 43).take 4 = ["דאית", "ליה", "שותפות", "בגוה"]) ∧
    (interest a p ≠ p ↔ a = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 51).take 4 = ["בשוגג", "פטור", "במזיד", "חייב"] ∧
     (words.drop 55).take 6 = ["הכא", "נמי", "דאית", "ליה", "שותפות", "בגוה"]) ∧
    (liable p true ≠ liable p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PartnershipInTheTwoObjections
