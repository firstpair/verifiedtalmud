import VerifiedTalmud.Catalog
/-! 78a:9–10. Model each proposed limiting reason as a counterexample to extending one clause. The origin argument singles out only the Egyptian case in the passage’s categories. The other limitation concerns duration. No single proposed reason accounts for both clauses. -/
namespace Talmud.TwoGenealogicalClausesNeeded
open Catalog

def paragraph9 : List String := ["דאי", "כתב", "רחמנא", "הכא", "משום", "דבא", "מטיפה", "פסולה", "אבל", "ממזר", "דבא", "מטיפה", "כשרה", "אימא", "לא"]
def paragraph10 : List String := ["ואי", "כתב", "רחמנא", "גבי", "ממזר", "משום", "דאין", "ראוי", "לבא", "בקהל", "לעולם", "אבל", "הכא", "אימא", "לא", "צריכא"]

def words : List String := paragraph9 ++ paragraph10
def context78ap8 : List String := ["ואיצטריך", "למיכתב", "להם", "הכא", "ואיצטריך", "למיכתב", "לו", "גבי", "ממזר"]
inductive Reason where
  | origin | duration
  deriving DecidableEq
inductive CaseKind where
  | egyptian | mamzer
  deriving DecidableEq
def special (r : Reason) (x : CaseKind) :=
  match r, x with
  | .origin, .egyptian | .duration, .mamzer => true
  | _, _ => false

theorem textualCase (x : CaseKind) :
    ((words.drop 4).take 4 = ["משום", "דבא", "מטיפה", "פסולה"] ∧
     (words.drop 8).take 5 = ["אבל", "ממזר", "דבא", "מטיפה", "כשרה"]) ∧
    ((context78ap8.drop 0).take 9 = ["ואיצטריך", "למיכתב", "להם", "הכא", "ואיצטריך", "למיכתב", "לו", "גבי", "ממזר"] ∧ (special .origin x = true ↔ x = .egyptian)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Reason) :
    ((words.drop 20).take 6 = ["משום", "דאין", "ראוי", "לבא", "בקהל", "לעולם"] ∧
     (words.drop 26).take 5 = ["אבל", "הכא", "אימא", "לא", "צריכא"]) ∧
    ((context78ap8.drop 0).take 9 = ["ואיצטריך", "למיכתב", "להם", "הכא", "ואיצטריך", "למיכתב", "לו", "גבי", "ממזר"] ∧ ((special .duration .mamzer = true) ∧ ¬(special r .egyptian = true ∧ special r .mamzer = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoGenealogicalClausesNeeded
