import VerifiedTalmud.Catalog
/-! 73b:14–16. Track permission to offer wine independently and the requirement of accompanying libations separately. The two initial objections concern opposite coordinates. Holding accompaniment fixed, removing independent wine suffices exactly when accompaniment is included. Conversely, adding accompaniment alone suffices if independent wine was absent. -/
namespace Talmud.WineAndAccompaniments
open Catalog

def paragraph14 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "(במדבר", "טו,", "יג)", "אזרח", "אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים", "יכול", "לא", "תהא", "עולתו", "טעונה", "נסכים", "תלמוד", "לאמר", "ככה", "מני", "לא", "ר'", "יוסי", "הגלילי", "ולא", "רבי", "עקיבא"]
def paragraph15 : List String := ["אי", "רבי", "יוסי", "הגלילי", "הא", "אמר", "אפילו", "יין", "נמי", "אי", "ר'", "עקיבא", "הא", "אמר", "עולה", "אין", "מידי", "אחרינא", "לא"]
def paragraph16 : List String := ["איבעית", "אימא", "ר'", "יוסי", "הגלילי", "ואיבעית", "אימא", "רבי", "עקיבא", "איבעית", "אימא", "ר'", "יוסי", "הגלילי", "סמי", "מההיא", "יין", "ואיבעית", "אימא", "רבי", "עקיבא", "עולה", "וכל", "חבירתה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fitsWine (independent attached : Bool) := !independent && attached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 30).take 1 = ["הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 33).take 1 = ["עקיבא"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 8 = ["אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים"] ∧
     (words.drop 17).take 6 = ["יכול", "לא", "תהא", "עולתו", "טעונה", "נסכים"]) ∧
    (fitsWine x y = true ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (a i : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 67).take 3 = ["סמי", "מההיא", "יין"] ∧
     (words.drop 74).take 3 = ["עולה", "וכל", "חבירתה:"]) ∧
    ((fitsWine false a && fitsWine i true) = true ↔ a = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.WineAndAccompaniments
