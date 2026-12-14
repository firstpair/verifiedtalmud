import VerifiedTalmud.Catalog
/-! 16b:3–4. The standing grain, the sheaves and the pile before it is smoothed: three stages; the flag adds dough, which the baraita does not list. He adds dough as a fourth stage, so the mitzva is never nullified by grinding; Rabbi Yishmael is taken as the Tanna Rabbi Yishmael ben Elisha. -/
namespace Talmud.PeahFromGrainOrDough
open Catalog

def paragraph3 : List String := ["דמשכחת", "לה", "בקיימו", "ולא", "קיימו", "ביטלו", "ולא", "ביטלו", "דתנן", "מצות", "פאה", "להפריש", "מן", "הקמה", "לא", "הפריש", "מן", "הקמה", "מפריש", "מן", "העומרין", "לא", "הפריש", "מן", "העומרין", "מפריש", "מן", "הכרי", "עד", "שלא", "מירח", "מירחו", "מעשר", "ונותן", "לו"]
def paragraph4 : List String := ["כדרבי", "ישמעאל", "דאמר", "אף", "מפריש", "מן", "העיסה", "ולר'", "ישמעאל", "נמי", "משכחת", "לה", "דאכל", "עיסה"]

def words : List String := paragraph3 ++ paragraph4
abbrev peahStages (fromDough : Bool) : Nat := if fromDough then 4 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 36).take 3 = ["ישמעאל", "דאמר", "אף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 5 = ["מצות", "פאה", "להפריש", "מן", "הקמה"]) ∧
    (peahStages false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 6 = ["ישמעאל", "דאמר", "אף", "מפריש", "מן", "העיסה"]) ∧
    (peahStages true = peahStages false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahFromGrainOrDough
