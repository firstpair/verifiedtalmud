import VerifiedTalmud.Catalog
/-! 35b:14–16. If the child is not viable, the man who performed halitza is forbidden to her relatives. The second flag marks a viable child. The first flag is Rabbi Yoḥanan’s view that the levirate union with a pregnant woman counts. If the child is not viable he keeps her without a new act. -/
namespace Talmud.HalitzaOfAPregnantWidow
open Catalog

def paragraph14 : List String := ["א\"ד", "איתיביה", "ריש", "לקיש", "לר'", "יוחנן", "אין", "הולד", "של", "קיימא", "הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו", "ופסלה", "מן", "הכהונה", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "היינו", "דקתני", "פסלה", "מן", "הכהונה", "לחומרא", "ולא", "קתני", "אינה", "צריכה", "חליצה", "מן", "האחין"]
def paragraph15 : List String := ["אלא", "לדידך", "אינה", "צריכה", "חליצה", "מן", "האחין", "מיבעי", "ליה", "א\"ל", "אין", "הכי", "נמי", "ואיידי", "דתנא", "רישא", "לא", "פסלה", "תנא", "סיפא", "פסלה"]
def paragraph16 : List String := ["איתיביה", "רבי", "יוחנן", "לר\"ל", "אין", "הולד", "של", "קיימא", "יקיים", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "שמה", "חליצה", "וביאת", "מעוברת", "שמה", "ביאה", "משום", "הכי", "קתני", "יקיים"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayKeep (yochananView viable : Bool) : Bool := !viable && yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["איתיביה", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 61).take 3 = ["איתיביה", "רבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["אין", "הולד", "של", "קיימא", "הוא", "אסור", "בקרובותיה"]) ∧
    (mayKeep y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 77).take 8 = ["וביאת", "מעוברת", "שמה", "ביאה", "משום", "הכי", "קתני", "יקיים"]) ∧
    (mayKeep y false = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HalitzaOfAPregnantWidow
