import VerifiedTalmud.Catalog
/-! 11b:7–8. Kind 0 is a menstruating woman, 1 a woman in the blood of purity, 2 a virgin whose blood is pure. Only the first two are excepted, so a virgin needs examination; the clauses seem to conflict. Where she has had intercourse an examination is useless, since the color may be attributed to the intercourse, so she is exempt; where she has not, she must examine. The second flag marks a healed wound, after which the exemption ends. -/
namespace Talmud.VirginExamAfterIntercourse
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "אימא", "רישא", "חוץ", "מן", "הנדה", "והיושבת", "על", "דם", "טוהר", "הוא", "דלא", "בעיא", "בדיקה", "אבל", "בתולה", "שדמיה", "טהורין", "בעיא", "בדיקה", "אלא", "קשיין", "אהדדי"]
def paragraph8 : List String := ["כאן", "ששמשה", "דאימא", "שמש", "עכרן", "כאן", "שלא", "שמשה"]

def words : List String := paragraph7 ++ paragraph8
abbrev exemptFirstClause (kind : Nat) : Bool := kind == 0 || kind == 1
abbrev virginNeedsExam (hadIntercourse woundHealed : Bool) : Bool := !hadIntercourse || woundHealed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 11 = ["חוץ", "מן", "הנדה", "והיושבת", "על", "דם", "טוהר", "הוא", "דלא", "בעיא", "בדיקה"]) ∧
    (exemptFirstClause 0 = true ∧ exemptFirstClause 1 = true ∧ exemptFirstClause 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["כאן", "ששמשה", "דאימא", "שמש", "עכרן", "כאן", "שלא", "שמשה"]) ∧
    (virginNeedsExam true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.VirginExamAfterIntercourse
