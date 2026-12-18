import VerifiedTalmud.Catalog
/-! 64a:1–2. The child answers Elijah in the dialogue from 63b. The reply allows attachment to develop later. Model two sufficient explanations for the observed devotion. Only if acquired attachment is excluded does observed devotion force the initial explanation in this two-cause model. The answer disputes precisely that exclusion. -/
namespace Talmud.AttachmentAndTheOriginalMotive
open Catalog

def paragraph1 : List String := ["הס", "שלא", "להזכיר", "בשם", "ה'", "שלא", "לימדו", "אביו", "ואמו"]
def paragraph2 : List String := ["מיד", "הוציא", "יראתו", "מחיקו", "ומחבקה", "ומנשקה", "עד", "שנבקעה", "כריסו", "ונפלה", "יראתו", "לארץ", "ונפל", "הוא", "עליה", "לקיים", "מה", "שנאמר", "(ויקרא", "כו,", "ד)", "ונתתי", "פגריכם", "על", "פגרי", "גלוליכם", "בתר", "דאביקו", "ביה"]

def words : List String := paragraph1 ++ paragraph2
abbrev consistent1590 (initial attached observed : Bool) := observed = (initial || attached)
def inPassage (p : Person) : Bool := [«elijah»].contains p

theorem textualCase (i : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 0).take 9 = ["הס", "שלא", "להזכיר", "בשם", "ה'", "שלא", "לימדו", "אביו", "ואמו"] ∧
     (words.drop 35).take 3 = ["בתר", "דאביקו", "ביה"]) ∧
    (consistent1590 i true true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 9).take 6 = ["מיד", "הוציא", "יראתו", "מחיקו", "ומחבקה", "ומנשקה"] ∧
     (words.drop 35).take 3 = ["בתר", "דאביקו", "ביה"]) ∧
    ((∀ i : Bool, consistent1590 i a true → i = true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AttachmentAndTheOriginalMotive
