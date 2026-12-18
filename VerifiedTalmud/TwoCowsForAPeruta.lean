import VerifiedTalmud.Catalog
/-! 96a:9–15. Rami bar Hama’s dilemma. Measure in half perutot: counting by the borrower sums the cows, counting by each cow does not. On either measure one cow’s half peruta falls short. -/
namespace Talmud.TwoCowsForAPeruta
open Catalog

def paragraph9 : List String := ["בעי", "רמי", "בר", "חמא", "שאלה", "לרבעה", "מהו", "כדשיילי", "אינשי", "בעינן", "ולהכי", "לא", "שיילי", "אינשי", "או", "דלמא", "טעמא", "מאי", "משום", "הנאה", "והאי", "נמי", "הא", "אית", "ליה", "הנאה"]
def paragraph10 : List String := ["שאלה", "ליראות", "בה", "מהו", "ממונא", "בעינן", "והאיכא", "או", "דלמא", "ממונא", "דאית", "ליה", "הנאה", "מיניה", "בעינן", "וליכא"]
def paragraph11 : List String := ["שאלה", "לעשות", "בה", "פחות", "מפרוטה", "מהו", "ממונא", "בעינן", "ואיכא", "או", "דלמא", "כל", "פחות", "מפרוטה", "לא", "כלום", "היא"]
def paragraph12 : List String := ["שאל", "שתי", "פרות", "לעשות", "בהן", "פרוטה", "מהו", "מי", "אמרינן", "זיל", "בתר", "שואל", "ומשאיל", "ואיכא", "או", "דלמא", "זיל", "בתר", "פרות", "וכל", "חדא", "וחדא", "ליכא", "ממונא"]
def paragraph13 : List String := ["שאל", "משותפין", "ונשאל", "לו", "אחד", "מהן", "מהו", "כולו", "בעליו", "בעינן", "והא", "ליכא", "או", "דלמא", "מההוא", "פלגא", "דידיה", "מיהא", "מיפטר"]
def paragraph14 : List String := ["שותפין", "ששאלו", "ונשאל", "לאחד", "מהן", "מהו", "כולו", "שואל", "בעינן", "וליכא", "או", "דלמא", "בההיא", "פלגא", "דשיילי", "מיהת", "מיפטר"]
def paragraph15 : List String := ["שאל", "מהאשה", "ונשאל", "בעלה", "אשה", "ששאלה", "ונשאל", "לבעל", "מהו", "קנין", "פירות", "כקנין", "גוף", "דמי", "או", "לא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev byBorrower2236 (a b : Nat) : Bool := decide (2 ≤ a + b)
abbrev byCows2236 (a b : Nat) : Bool := decide (2 ≤ a) && decide (2 ≤ b)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 59).take 7 = ["שאל", "שתי", "פרות", "לעשות", "בהן", "פרוטה", "מהו"]) ∧
    (byBorrower2236 1 1 = true ∧ byCows2236 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 42).take 6 = ["שאלה", "לעשות", "בה", "פחות", "מפרוטה", "מהו"]) ∧
    (byBorrower2236 1 0 = false ∧ byCows2236 1 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCowsForAPeruta
