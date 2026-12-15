import VerifiedTalmud.Catalog
/-! 47a:12–13. Count completed months and consider only the stated waiting condition. Apply the quoted Mishnah separately to a widow and a divorcée with different elapsed times. -/
namespace Talmud.ThreeMonthsAcrossTwoMarriageRules
open Catalog

def paragraph12 : List String := ["אלא", "מהא", "דתנן", "היבמה", "לא", "תחלוץ", "ולא", "תתייבם", "עד", "שיהו", "לה", "שלשה", "חדשים"]
def paragraph13 : List String := ["וכן", "שאר", "כל", "הנשים", "לא", "ינשאו", "ולא", "יתארסו", "עד", "שיהו", "להן", "שלשה", "חדשים", "אחד", "בתולות", "ואחד", "בעולות", "אחד", "אלמנות", "ואחד", "גרושות", "אחד", "ארוסות", "ואחד", "נשואות"]

def words : List String := paragraph12 ++ paragraph13
abbrev waitComplete (months : Nat) := 3 ≤ months
abbrev remainingMonths (months : Nat) := 3 - months

theorem textualCase (n k : Nat) :
    ((words.drop 3).take 10 = ["היבמה", "לא", "תחלוץ", "ולא", "תתייבם", "עד", "שיהו", "לה", "שלשה", "חדשים"]) ∧
    (waitComplete (n+k) ↔ remainingMonths n ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold waitComplete remainingMonths
  omega

theorem consequence (a b : Nat) :
    ((words.drop 13).take 13 = ["וכן", "שאר", "כל", "הנשים", "לא", "ינשאו", "ולא", "יתארסו", "עד", "שיהו", "להן", "שלשה", "חדשים"] ∧
     (words.drop 30).take 4 = ["אחד", "אלמנות", "ואחד", "גרושות"]) ∧
    (waitComplete a ∧ waitComplete b ↔ remainingMonths (min a b) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold waitComplete remainingMonths
  omega

end Talmud.ThreeMonthsAcrossTwoMarriageRules
