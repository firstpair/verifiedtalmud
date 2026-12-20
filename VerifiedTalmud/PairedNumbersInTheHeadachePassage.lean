import VerifiedTalmud.Catalog
/-! 68b:21, 68b:22, 68b:23. Read the repeated three hundred as a count for each of two sides. The sum is six hundred, and equal counts with this sum are unique. This is textual arithmetic only. The alternative repeats sixty on each side. Five copies of its total give the first total. Compare the two separate descriptions without adding them together or inferring effectiveness. Preserve the text’s explicit warning about the eyes and distinguish arrival and departure. Model the two narrative occasions, without making a medical recommendation. -/
namespace Talmud.PairedNumbersInTheHeadachePassage
open Catalog

def paragraph21 : List String := ["לדמא", "דרישא", "ליתי", "שורבינא", "ובינא", "ואסא", "דרא", "וזיתא", "וחילפא", "וחילפי", "דימא", "ויבלא", "ולישלוקינהו", "בהדי", "הדדי", "ולנטול", "תלת", "מאה", "כסי", "אהאי", "גיסא", "דרישא", "ותלת", "מאה", "כסי", "אהאי", "גיסא", "דרישא"]
def paragraph22 : List String := ["ואי", "לא", "ליתי", "ורדא", "חיורא", "דקאי", "בחד", "דרא", "ולישלקיה", "ולינטול", "שיתין", "כסי", "אהאי", "גיסא", "דרישא", "ושיתין", "כסי", "אהאי", "גיסא", "דרישא"]
def paragraph23 : List String := ["לצליחתא", "ליתי", "תרנגולא", "ברא", "ולישחטיה", "בזוזא", "חיורא", "אההוא", "גיסא", "דכייב", "ליה", "ונזדהר", "מדמיה", "דלא", "לסמינהו", "לעיניה", "וליתלייה", "בסיפא", "דבבא", "דכי", "עייל", "חייף", "ביה", "וכי", "נפיק", "חייף", "ביה"]
def words : List String := paragraph21 ++ paragraph22 ++ paragraph23

def pairTotal (n : Nat) := n+n
def contact (enter leave : Bool) := (if enter then 1 else 0) + (if leave then 1 else 0)

theorem sides (n : Nat) :
    ((words.drop 16).take 12 = ["תלת", "מאה", "כסי", "אהאי", "גיסא", "דרישא", "ותלת", "מאה", "כסי", "אהאי", "גיסא", "דרישא"]) ∧
    (pairTotal 300 = 600 ∧ (pairTotal n = 600 ↔ n = 300)) := by
  refine ⟨by decide, ?_⟩
  unfold pairTotal
  omega

theorem alternative (n : Nat) :
    ((words.drop 28).take 2 = ["ואי", "לא"] ∧
     (words.drop 38).take 10 = ["שיתין", "כסי", "אהאי", "גיסא", "דרישא", "ושיתין", "כסי", "אהאי", "גיסא", "דרישא"]) ∧
    (pairTotal 300 = 5 * pairTotal 60 ∧ (5 * pairTotal n = pairTotal 300 ↔ n = 60)) := by
  refine ⟨by decide, ?_⟩
  unfold pairTotal
  omega

theorem directions (i o : Bool) :
    ((words.drop 59).take 5 = ["ונזדהר", "מדמיה", "דלא", "לסמינהו", "לעיניה"] ∧
     (words.drop 67).take 8 = ["דכי", "עייל", "חייף", "ביה", "וכי", "נפיק", "חייף", "ביה"]) ∧
    ((contact i o = 2 ↔ i = true ∧ o = true) ∧ contact i o = contact o i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.PairedNumbersInTheHeadachePassage
