import VerifiedTalmud.Catalog
/-! 7b:15. Rabbi Elazar compares it to the blood of a burnt offering; the flags mark the right thumb, a second blow, and a journey for a mitzvah. Rava requires all three conditions; on the way to a mitzvah the outcome still depends on the thumb and the second blow. -/
namespace Talmud.BloodOfAStubbedThumb
open Catalog

def words : List String := ["ואמר", "ר'", "חנינא", "אין", "אדם", "נוקף", "אצבעו", "מלמטה", "אלא", "א\"כ", "מכריזין", "עליו", "מלמעלה", "שנאמר", "(תהלים", "לז,", "כג)", "מה'", "מצעדי", "גבר", "כוננו", "(משלי", "כ,", "כד)", "ואדם", "מה", "יבין", "דרכו", "א\"ר", "אלעזר", "דם", "ניקוף", "מרצה", "כדם", "עולה", "אמר", "רבא", "בגודל", "ימין", "ובניקוף", "שני", "והוא", "דקאזיל", "לדבר", "מצוה"]

abbrev atones (rightThumb secondBlow onMitzvah : Bool) := rightThumb && secondBlow && onMitzvah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 4 = ["חנינא", "אין", "אדם", "נוקף"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 3 = ["אלעזר", "דם", "ניקוף"]) else
  if p = «rava» then decide ((words.drop 35).take 3 = ["אמר", "רבא", "בגודל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 5 = ["דם", "ניקוף", "מרצה", "כדם", "עולה"]) ∧
    (atones true true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 8 = ["בגודל", "ימין", "ובניקוף", "שני", "והוא", "דקאזיל", "לדבר", "מצוה"]) ∧
    (atones r s true = (r && s)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.BloodOfAStubbedThumb
