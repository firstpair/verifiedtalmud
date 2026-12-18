import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TitheIntent
open Catalog
set_option autoImplicit false

def works (p : Person) (i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ i ∨ p=«rabbi-meir» ∧ False

def attribution11 : List String := ["מעשר", "שני", "בין", "בשוגג", "בין", "במזיד", "לא", "קידש", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "שוגג", "לא", "קידש", "מזיד", "קידש", "וכו'", "מנא", "הני", "מילי", "אמר", "רב", "אחא", "בריה", "דרבא", "משמיה", "דגמרא", "(ויקרא", "כז,", "ל)", "וכל", "מעשר", "הארץ", "מזרע", "הארץ", "מפרי", "העץ", "לה'", "הוא", "קדש", "לה'", "לה'", "הוא", "ולא", "לקדש", "בו", "אשה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((attribution11.drop 24).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem difference (i : Prop) : (participant «rav-aha-b-rava» = true) ∧
    (works «rabbi-yehudah-b-ilai» i ∧ ¬works «rabbi-meir» i ↔ i) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold works at *
  grind

theorem identify (p : Person) (i : Prop) (a : works p i) : (participant «rav-aha-b-rava» = true) ∧
    (p=«rabbi-yehudah-b-ilai» ∧ i ∧ ¬works «rabbi-meir» i) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold works at *
  grind

end Talmud.TitheIntent
