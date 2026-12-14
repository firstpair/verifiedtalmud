import VerifiedTalmud.Catalog
/-! 92a:13–14. The first flag marks giving one’s bread; the second marks a recipient with knowledge. The first flag marks a person without knowledge; the second marks the end of his days. -/
namespace Talmud.BreadGivenToOneWithoutKnowledge
open Catalog

def paragraph13 : List String := ["וא\"ר", "אלעזר", "כל", "הנותן", "פיתו", "למי", "שאין", "בו", "דעה", "יסורין", "באין", "עליו", "שנאמר", "(עובדיה", "א,", "ז)", "לחמך", "ישימו", "מזור", "תחתיך", "אין", "תבונה", "בו", "ואין", "מזור", "אלא", "יסורין", "שנאמר", "(הושע", "ה,", "יג)", "וירא", "אפרים", "את", "חליו", "ויהודה", "את", "מזורו"]
def paragraph14 : List String := ["ואמר", "ר'", "אלעזר", "כל", "אדם", "שאין", "בו", "דעה", "לסוף", "גולה", "שנאמר", "(ישעיהו", "ה,", "יג)", "לכן", "גלה", "עמי", "מבלי", "דעת"]

def words : List String := paragraph13 ++ paragraph14
abbrev suffers (givesBread recipientKnows : Bool) : Bool := givesBread && !recipientKnows
abbrev endsInExile (lacksKnowledge atTheEnd : Bool) : Bool := lacksKnowledge && atTheEnd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 7 = ["כל", "הנותן", "פיתו", "למי", "שאין", "בו", "דעה"]) ∧
    (suffers true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 7 = ["כל", "אדם", "שאין", "בו", "דעה", "לסוף", "גולה"]) ∧
    (endsInExile l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BreadGivenToOneWithoutKnowledge
