import VerifiedTalmud.Catalog
/-! 50b:6–10. In the debt reading, only the instructions are documented. Give two possible loan dates before both instructions. Swapping them preserves the recorded sequence. Model the gift reading with redistribution and sufficient value in the last gift. Equal quality is a separate proposed answer. -/
namespace Talmud.LastGiftBearsTheLoss
open Catalog

def paragraph6 : List String := ["ואע\"ג", "דקמא", "בינונית", "ובתרא", "זיבורית", "מזיבורית", "גבי", "מבינונית", "לא", "גבי", "ש\"מ", "במתנה", "נמי", "עבוד", "רבנן", "תקנתא"]
def paragraph7 : List String := ["הכא", "במאי", "עסקינן", "בבעל", "חוב", "והא", "תנו", "קאמר", "תנו", "בחובי"]
def paragraph8 : List String := ["וליחזי", "שטרא", "דמאן", "קדים", "דליכא", "שטרא", "והא", "כל", "הקודם", "בשטר", "קאמר", "בשטר", "פקדתא"]
def paragraph9 : List String := ["ואב\"א", "אפילו", "מתנה", "נמי", "ולא", "קשיא", "מאי", "גובה", "מן", "האחרון", "אין", "נפסד", "אלא", "אחרון"]
def paragraph10 : List String := ["ואב\"א", "דשוו", "כולהו", "להדדי:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev remaining (first last debt : Nat) := first + last - debt

theorem textualCase (i j : Nat) :
    ((words.drop 0).take 5 = ["ואע\"ג", "דקמא", "בינונית", "ובתרא", "זיבורית"] ∧
     (words.drop 16).take 5 = ["הכא", "במאי", "עסקינן", "בבעל", "חוב"] ∧
     (words.drop 30).take 2 = ["דליכא", "שטרא"] ∧
     (words.drop 37).take 2 = ["בשטר", "פקדתא"]) ∧
    (2 ≤ i → i < j → ∃ a b : Nat, a < b ∧ b < i ∧ a < j ∧ a < i ∧ b < j ∧ (a,b,i,j) ≠ (b,a,i,j)) := by
  refine ⟨by decide, ?_⟩
  intro hi hij; refine ⟨i-2,i-1,?_⟩; simp only [ne_eq, Prod.mk.injEq]; omega

theorem consequence (a b d : Nat) :
    ((words.drop 45).take 8 = ["מאי", "גובה", "מן", "האחרון", "אין", "נפסד", "אלא", "אחרון"] ∧
     (words.drop 53).take 4 = ["ואב\"א", "דשוו", "כולהו", "להדדי:"]) ∧
    (d ≤ b → remaining a b d = a + (b-d) ∧ a ≤ remaining a b d) := by
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

end Talmud.LastGiftBearsTheLoss
