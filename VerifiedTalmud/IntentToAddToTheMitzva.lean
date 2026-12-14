import VerifiedTalmud.Catalog
/-! 96a:1–5. The first flag marks Rabban Gamliel’s view that intent is needed; the first tanna holds it is not. The seven commanded days are taken from the verse; the passage names only the eighth. -/
namespace Talmud.IntentToAddToTheMitzva
open Catalog

def paragraph1 : List String := ["ואיבעית", "אימא", "דכ\"ע", "לצאת", "לא", "בעי", "כוונה", "והכא", "לעבור", "משום", "בל", "תוסיף", "קמיפלגי", "דתנא", "קמא", "סבר", "לעבור", "משום", "בל", "תוסיף", "לא", "בעי", "כוונה", "ורבן", "גמליאל", "סבר", "לעבור", "משום", "בל", "תוסיף", "בעי", "כוונה"]
def paragraph2 : List String := ["ואיבעית", "אימא", "אי", "דסבירא", "לן", "דשבת", "זמן", "תפילין", "דכ\"ע", "לא", "לעבור", "בעי", "כוונה", "ולא", "לצאת", "בעי", "כוונה"]
def paragraph3 : List String := ["והכא", "בלעבור", "שלא", "בזמנו", "קמיפלגי", "תנא", "קמא", "סבר", "לא", "בעי", "כוונה", "ורבן", "גמליאל", "סבר", "לעבור", "שלא", "בזמנו", "בעי", "כוונה"]
def paragraph4 : List String := ["אי", "הכי", "לרבי", "מאיר", "זוג", "אחד", "נמי", "לא"]
def paragraph5 : List String := ["ועוד", "הישן", "בשמיני", "בסוכה", "ילקה", "אלא", "מחוורתא", "כדשנינן", "מעיקרא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev violates (intentNeeded intends : Bool) := !intentNeeded || intends

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 23).take 5 = ["ורבן", "גמליאל", "סבר", "לעבור", "משום"]) else
  if p = «rabbi-meir» then decide ((words.drop 70).take 3 = ["לרבי", "מאיר", "זוג"]) else
  false

theorem textualCase (n i : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 9 = ["ורבן", "גמליאל", "סבר", "לעבור", "משום", "בל", "תוסיף", "בעי", "כוונה"]) ∧
    (violates n i = false ↔ (n = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases i <;> decide

theorem consequence (commanded slept : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 77).take 4 = ["הישן", "בשמיני", "בסוכה", "ילקה"]) ∧
    (commanded = 7 → slept = commanded + 1 → slept = 8 ∧ commanded < slept) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IntentToAddToTheMitzva
