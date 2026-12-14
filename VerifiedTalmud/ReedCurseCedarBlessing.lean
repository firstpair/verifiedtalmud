import VerifiedTalmud.Catalog
/-! 20a:14–15. The flags mark standing by water and a stock that renews itself. Code the reed as 1 and the cedar as 2. Ahijah cursed Israel with the reed, Balaam blessed them with the cedar, which the south wind uproots. -/
namespace Talmud.ReedCurseCedarBlessing
open Catalog

def paragraph14 : List String := ["אחיה", "השילוני", "קללן", "בקנה", "אמר", "להם", "לישראל", "והכה", "ה'", "את", "ישראל", "כאשר", "ינוד", "הקנה", "מה", "קנה", "זה", "עומד", "במקום", "מים", "וגזעו", "מחליף", "ושרשיו", "מרובין", "ואפילו", "כל", "הרוחות", "שבעולם", "באות", "ונושבות", "בו", "אין", "מזיזות", "אותו", "ממקומו", "אלא", "הולך", "ובא", "עמהן", "דממו", "הרוחות", "עמד", "הקנה", "במקומו"]
def paragraph15 : List String := ["אבל", "בלעם", "הרשע", "בירכן", "בארז", "שנאמר", "(במדבר", "כד,", "ו)", "כארזים", "(עלי", "מים)", "מה", "ארז", "זה", "אינו", "עומד", "במקום", "מים", "ואין", "גזעו", "מחליף", "ואין", "שרשיו", "מרובין", "אפילו", "כל", "הרוחות", "שבעולם", "נושבות", "בו", "אין", "מזיזות", "אותו", "ממקומו", "כיון", "שנשבה", "בו", "רוח", "דרומית", "עוקרתו", "והופכתו", "על", "פניו", "ולא", "עוד", "אלא", "שזכה", "קנה", "ליטול", "הימנו", "קולמוס", "לכתוב", "בו", "ספר", "תורה", "נביאים", "וכתובים"]

def words : List String := paragraph14 ++ paragraph15
abbrev standsFirm (nearWater renewingStock : Bool) : Bool := nearWater && renewingStock
abbrev imageUsedBy (p : Person) : Nat := if p = «ahijah-the-shilonite» then 1 else if p = «balaam» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «ahijah-the-shilonite» then decide ((words.drop 0).take 2 = ["אחיה", "השילוני"]) else
  if p = «balaam» then decide ((words.drop 45).take 1 = ["בלעם"]) else
  false

theorem textualCase (w g : Bool) :
    (inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 14).take 10 = ["מה", "קנה", "זה", "עומד", "במקום", "מים", "וגזעו", "מחליף", "ושרשיו", "מרובין"]) ∧
    (standsFirm w g = true ↔ w = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> decide

theorem consequence  :
    (inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 56).take 10 = ["מה", "ארז", "זה", "אינו", "עומד", "במקום", "מים", "ואין", "גזעו", "מחליף"]) ∧
    (imageUsedBy «balaam» = 2 ∧ imageUsedBy «ahijah-the-shilonite» = 1 ∧ standsFirm false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedCurseCedarBlessing
