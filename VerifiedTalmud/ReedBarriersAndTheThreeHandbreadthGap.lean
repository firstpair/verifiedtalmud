import VerifiedTalmud.Catalog
/-! 19b:26–29. Use whole handbreadths and the strict threshold for successive reeds. Track two possible comparisons, leaving the interpretation of the reed partition open. -/
namespace Talmud.ReedBarriersAndTheThreeHandbreadthGap
open Catalog

def paragraph26 : List String := ["לא", "גודריתא", "דקני", "אי", "הכי", "היינו", "אילן"]
def paragraph27 : List String := ["ואלא", "מאי", "קנה", "קנה", "פחות", "משלשה", "היינו", "גדר", "אלא", "מאי", "אית", "לך", "למימר", "תרי", "גווני", "גדר", "הכא", "נמי", "תרי", "גווני", "אילן"]
def paragraph28 : List String := ["איכא", "דאמרי", "גודריתא", "דקני", "קא", "מיבעיא", "ליה", "גודריתא", "דקני", "מאי", "א\"ל", "תניתוה", "היה", "שם", "גדר", "או", "אילן", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד", "מאי", "לאו", "גודריתא", "דקני"]
def paragraph29 : List String := ["לא", "קנה", "קנה", "פחות", "משלשה", "אי", "הכי", "היינו", "גדר"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29
abbrev fenceLike (gap : Nat) := gap < 3
abbrev comparable (clump : Bool) (gap : Nat) := clump = true ∨ fenceLike gap

theorem textualCase (n : Nat) :
    ((words.drop 9).take 6 = ["קנה", "קנה", "פחות", "משלשה", "היינו", "גדר"]) ∧
    (fenceLike n ∧ ¬ fenceLike (n+1) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold fenceLike
  omega

theorem consequence (n : Nat) :
    ((words.drop 30).take 5 = ["גודריתא", "דקני", "קא", "מיבעיא", "ליה"] ∧
     (words.drop 55).take 9 = ["לא", "קנה", "קנה", "פחות", "משלשה", "אי", "הכי", "היינו", "גדר"]) ∧
    (comparable true n ∧ ¬ comparable false n ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [comparable, fenceLike]

end Talmud.ReedBarriersAndTheThreeHandbreadthGap
