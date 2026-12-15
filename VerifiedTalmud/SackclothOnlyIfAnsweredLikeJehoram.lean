import VerifiedTalmud.Catalog
/-! 14b:12. The first flag says he is an important person, the second that he is sure to be answered. An important person may do so only when sure to be answered. Jehoram son of Ahab, who wore sackcloth on his flesh beneath his garments (II Kings 6:30); one who will be answered may wear it in any case. -/
namespace Talmud.SackclothOnlyIfAnsweredLikeJehoram
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "אין", "אדם", "חשוב", "רשאי", "לחגור", "שק", "אלא", "אם", "כן", "נענה", "כיהורם", "בן", "אחאב", "שנאמר", "(מלכים", "ב", "ו,", "ל)", "ויהי", "כשמוע", "המלך", "את", "דברי", "האשה", "ויקרע", "את", "בגדיו", "והוא", "עובר", "על", "החומה", "וירא", "העם", "והנה", "השק", "על", "בשרו", "וגו'"]

abbrev mayWearSackcloth (important certainAnswered : Bool) : Bool := !important || certainAnswered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["ואמר", "ר'", "אלעזר"]) else
  if p = «yehoram-(king-of-israel)» then decide ((words.drop 13).take 3 = ["כיהורם", "בן", "אחאב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «yehoram-(king-of-israel)» = true ∧
     (words.drop 3).take 6 = ["אין", "אדם", "חשוב", "רשאי", "לחגור", "שק"]) ∧
    (mayWearSackcloth true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «yehoram-(king-of-israel)» = true ∧
     (words.drop 13).take 3 = ["כיהורם", "בן", "אחאב"]) ∧
    (mayWearSackcloth i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SackclothOnlyIfAnsweredLikeJehoram
