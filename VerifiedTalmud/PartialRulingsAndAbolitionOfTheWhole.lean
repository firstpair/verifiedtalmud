import VerifiedTalmud.Catalog
/-! 3b:13–16. Count aspects of one prohibition with all other conditions for communal liability fixed. Treat the carrying example as one removed aspect of the Sabbath system. -/
namespace Talmud.PartialRulingsAndAbolitionOfTheWhole
open Catalog

def paragraph13 : List String := ["הורו", "ב\"ד", "לעקור", "את", "כל", "הגוף", "אמרו", "אין", "נדה", "בתורה", "אין", "שבת", "בתורה", "אין", "עבודת", "כוכבים", "בתורה", "הרי", "אלו", "פטורין", "הורו", "לבטל", "מקצת", "ולקיים", "מקצת", "הרי", "אלו", "חייבין"]
def paragraph14 : List String := ["כיצד", "אמרו", "יש", "נדה", "בתורה", "אבל", "הבא", "על", "שומרת", "יום", "כנגד", "יום", "פטור"]
def paragraph15 : List String := ["יש", "שבת", "בתורה", "אבל", "המוציא", "מרה\"י", "לרה\"ר", "פטור"]
def paragraph16 : List String := ["יש", "עבודת", "כוכבי'", "בתור'", "אבל", "המשתחוה", "פטור", "הרי", "אלו", "חייבין", "שנא'", "(ויקרא", "ד,", "יג)", "ונעלם", "דבר", "דבר", "ולא", "כל", "הגוף:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev partialError (removed retained : Nat) := 0 < removed ∧ 0 < retained

theorem textualCase (n k : Nat) :
    ((words.drop 0).take 6 = ["הורו", "ב\"ד", "לעקור", "את", "כל", "הגוף"] ∧
     (words.drop 20).take 8 = ["הורו", "לבטל", "מקצת", "ולקיים", "מקצת", "הרי", "אלו", "חייבין"]) ∧
    (partialError k (n-k) ↔ 0 < k ∧ k < n) := by
  refine ⟨by decide, ?_⟩
  unfold partialError
  omega

theorem consequence (n : Nat) :
    ((words.drop 41).take 8 = ["יש", "שבת", "בתורה", "אבל", "המוציא", "מרה\"י", "לרה\"ר", "פטור"] ∧
     (words.drop 65).take 4 = ["דבר", "ולא", "כל", "הגוף:"]) ∧
    (partialError 1 (n-1) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold partialError
  omega

end Talmud.PartialRulingsAndAbolitionOfTheWhole
