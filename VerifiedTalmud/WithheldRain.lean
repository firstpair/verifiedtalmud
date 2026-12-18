import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WithheldRain
open Catalog
set_option autoImplicit false

def reading (p : Person) (r t g : Prop) := p=«rav-ketina» ∧ (r → t) ∨ p=«rabbi-ammi» ∧ (r → g)

def attribution11 : List String := ["רב", "יוסף", "אמר", "מהכא", "(איוב", "לז,", "כא)", "ועתה", "לא", "ראו", "אור", "בהיר", "הוא", "בשחקים", "ורוח", "עברה", "ותטהרם", "ואין", "אור", "אלא", "תורה", "שנאמר", "(משלי", "ו,", "כג)", "כי", "נר", "מצוה", "ותורה", "אור", "בהיר", "הוא", "בשחקים", "תנא", "דבי", "ר'", "ישמעאל", "אפילו", "בשעה", "שרקיע", "נעשה", "בהורין", "בהורין", "להוריד", "טל", "ומטר", "רוח", "עברה", "ותטהרם"]
def attribution12 : List String := ["אמר", "ר'", "אמי", "אין", "הגשמים", "נעצרין", "אלא", "בעון", "גזל", "שנאמר", "(איוב", "לו,", "לב)", "על", "כפים", "כסה", "אור", "בעון", "כפים", "כסה", "אור", "ואין", "כפים", "אלא", "חמס", "שנאמר", "(יונה", "ג,", "ח)", "ומן", "החמס", "אשר", "בכפיהם", "ואין", "אור", "אלא", "מטר", "שנאמר", "(איוב", "לז,", "יא)", "יפיץ", "ענן", "אורו"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution11.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «book-of-job» then decide ((attribution11.drop 4).take 3 = ["(איוב", "לז,", "כא)"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution11.drop 36).take 1 = ["ישמעאל"]) else
  if p = «jonah» then decide ((attribution12.drop 26).take 3 = ["(יונה", "ג,", "ח)"]) else
  false

theorem joint (r t g : Prop) (x : reading «rav-ketina» r t g) (h : reading «rabbi-ammi» r t g) (k : r) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «jonah» = true) ∧
    (t ∧ g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-ketina» ≠ «rabbi-ammi» := by decide
  unfold reading at *
  grind

theorem discriminate (r t g : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «jonah» = true) ∧
    ((reading «rav-ketina» r t g ∧ ¬reading «rabbi-ammi» r t g) ↔ r ∧ t ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-ketina» ≠ «rabbi-ammi» := by decide
  unfold reading at *
  grind

end Talmud.WithheldRain
