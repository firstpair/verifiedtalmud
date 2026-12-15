import VerifiedTalmud.Catalog
/-! 15b:1–5. Fix payment for the forewarned case and test compatibility with the opening statement for ordinary damage. Leave the payment status of the innocuous ox open. The hypothetical extra clause is not part of the mishna. -/
namespace Talmud.ScopeOfTheOxAdmissionProof
open Catalog

def paragraph1 : List String := ["המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "הרי", "זה", "משלם", "על", "פי", "עצמו"]
def paragraph2 : List String := ["מאי", "לאו", "בתם"]
def paragraph3 : List String := ["לא", "במועד", "אבל", "תם", "מאי", "הכי", "נמי", "דאין", "משלם", "על", "פי", "עצמו", "אי", "הכי", "אדתני", "סיפא", "המית", "שורי", "את", "עבדו", "של", "פלוני", "אין", "משלם", "על", "פי", "עצמו", "לפלוג", "וליתני", "בדידיה"]
def paragraph4 : List String := ["בד\"א", "במועד", "אבל", "בתם", "אינו", "משלם", "על", "פי", "עצמו"]
def paragraph5 : List String := ["כולה", "במועד", "קמיירי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev fits (includesInnocuous paysOnAdmission : Bool) := !includesInnocuous || paysOnAdmission

theorem textualCase (p : Bool) :
    ((words.drop 8).take 6 = ["הרי", "זה", "משלם", "על", "פי", "עצמו"] ∧
     (words.drop 14).take 3 = ["מאי", "לאו", "בתם"]) ∧
    (fits true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 49).take 7 = ["אבל", "בתם", "אינו", "משלם", "על", "פי", "עצמו"] ∧
     (words.drop 56).take 3 = ["כולה", "במועד", "קמיירי"]) ∧
    (fits false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ScopeOfTheOxAdmissionProof
