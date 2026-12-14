import VerifiedTalmud.Catalog
/-! 102b:6–7. A true flag means the seller knew for whom he was transferring it. Rav Shmuel bar Sasarti, who objects next, has no catalog entry. A true flag means he bought the same kind he was sent to buy. -/
namespace Talmud.WheatForTheMoneyOwner
open Catalog

def paragraph6 : List String := ["מחכו", "עלה", "במערבא", "לר'", "יוחנן", "אליבא", "דר'", "יהודה", "וכי", "מי", "הודיעו", "לבעל", "חטין", "שיקנה", "חטין", "לבעל", "מעות", "מתקיף", "לה", "רב", "שמואל", "בר", "ססרטי", "אי", "הכי", "אפילו", "חטין", "וחטין", "נמי", "לא"]
def paragraph7 : List String := ["אמר", "רבי", "אבהו", "שאני", "חטין", "וחטין", "דשליחותיה", "קא", "עביד", "וכי", "בעל", "הבית", "דמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev acquires (informed : Bool) := informed
abbrev asAgent (sameKind : Bool) := sameKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 32).take 1 = ["אבהו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 9 = ["וכי", "מי", "הודיעו", "לבעל", "חטין", "שיקנה", "חטין", "לבעל", "מעות"]) ∧
    (acquires i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 36).take 3 = ["דשליחותיה", "קא", "עביד"]) ∧
    (asAgent k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WheatForTheMoneyOwner
