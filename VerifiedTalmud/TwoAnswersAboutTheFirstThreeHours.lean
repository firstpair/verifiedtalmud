import VerifiedTalmud.Catalog
/-! 4b:12–13. Compare the proposed reversal with the alternative which retains the order. Apply the truth distinction only within the second answer and compare the first activity with its alternative. -/
namespace Talmud.TwoAnswersAboutTheFirstThreeHours
open Catalog

def paragraph12 : List String := ["והא", "אמרת", "שלש", "ראשונות", "הקב\"ה", "יושב", "ועוסק", "בתורה", "איפוך"]
def paragraph13 : List String := ["ואיבעית", "אימא", "לעולם", "לא", "תיפוך", "תורה", "דכתיב", "בה", "אמת", "דכתיב", "(משלי", "כג,", "כג)", "אמת", "קנה", "ואל", "תמכור", "אין", "הקב\"ה", "עושה", "לפנים", "משורת", "הדין", "דין", "דלא", "כתיב", "ביה", "אמת", "הקב\"ה", "עושה", "לפנים", "משורת", "הדין:"]

def words : List String := paragraph12 ++ paragraph13
abbrev firstStudy (reverse : Bool) := !reverse
abbrev beyondLetter (study : Bool) := !study

theorem textualCase (r : Bool) :
    ((words.drop 2).take 7 = ["שלש", "ראשונות", "הקב\"ה", "יושב", "ועוסק", "בתורה", "איפוך"] ∧
     (words.drop 9).take 5 = ["ואיבעית", "אימא", "לעולם", "לא", "תיפוך"]) ∧
    (firstStudy r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 26).take 6 = ["אין", "הקב\"ה", "עושה", "לפנים", "משורת", "הדין"] ∧
     (words.drop 32).take 10 = ["דין", "דלא", "כתיב", "ביה", "אמת", "הקב\"ה", "עושה", "לפנים", "משורת", "הדין:"]) ∧
    (beyondLetter (firstStudy false) = false ∧ beyondLetter (!(firstStudy false)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAnswersAboutTheFirstThreeHours
