import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:17–18. The first flag marks an offence against another person. Without it the verse of favour applies. The debtor swore by the king’s life to repay a hundred dinars. The king forgives the slight to himself and sends him to appease the creditor. -/
namespace Talmud.DebtSwornBeforeTheKing
open Catalog

def paragraph17 : List String := ["ת\"ש", "שאלה", "בלוריא", "הגיורת", "את", "רבן", "גמליאל", "כתיב", "בתורתכם", "(דברים", "י,", "יז)", "אשר", "לא", "ישא", "פנים", "וכתיב", "(במדבר", "ו,", "כו)", "ישא", "ה'", "פניו", "אליך"]
def paragraph18 : List String := ["נטפל", "לה", "רבי", "יוסי", "הכהן", "אמר", "לה", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לאדם", "שנושה", "בחבירו", "מנה", "וקבע", "לו", "זמן", "בפני", "המלך", "ונשבע", "לו", "בחיי", "המלך", "הגיע", "זמן", "ולא", "פרעו", "בא", "לפייס", "את", "המלך", "ואמר", "לו", "עלבוני", "מחול", "לך", "לך", "ופייס", "את", "חבירך", "הכא", "נמי", "כאן", "בעבירות", "שבין", "אדם", "למקום", "כאן", "בעבירות", "שבין", "אדם", "לחבירו"]

def words : List String := paragraph17 ++ paragraph18
abbrev pardoned (againstFellow fellowAppeased : Bool) := !againstFellow || fellowAppeased

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 5).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yose-hakohen» then decide ((words.drop 26).take 3 = ["רבי", "יוסי", "הכהן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «beloria-the-convert» then decide ((paragraph17.drop 2).take 2 = ["בלוריא", "הגיורת"]) else
  false

theorem textualCase (a : Bool) :
    (participant «beloria-the-convert» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yose-hakohen» = true ∧
     (words.drop 12).take 4 = ["אשר", "לא", "ישא", "פנים"] ∧
     (words.drop 20).take 4 = ["ישא", "ה'", "פניו", "אליך"]) ∧
    (pardoned false a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f a : Bool) :
    (participant «beloria-the-convert» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yose-hakohen» = true ∧
     (words.drop 60).take 7 = ["עלבוני", "מחול", "לך", "לך", "ופייס", "את", "חבירך"]) ∧
    (pardoned f a = false ↔ f = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.DebtSwornBeforeTheKing
