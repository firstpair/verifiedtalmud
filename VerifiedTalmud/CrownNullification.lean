import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrownNullification
open Catalog
set_option autoImplicit false

def crown (p : Person) (r b u : Prop) := p=«rav-nachman-b-yaakov» ∧ ((¬r → b) ∧ (b → ¬u))

def attribution14 : List String := ["דכתיב", "(שמואל", "ב", "יב,", "ל)", "ויקח", "את", "עטרת", "מלכם", "מעל", "ראשו", "ומשקלה", "ככר", "זהב", "ומי", "שרי", "איסורי", "הנאה", "נינהו", "אמר", "רב", "נחמן", "איתי", "הגיתי", "בא", "וביטלה"]

def participant (p : Person) : Bool :=
  if p = «ittai-the-gittite» then decide ((attribution14.drop 22).take 2 = ["איתי", "הגיתי"]) else
  false

theorem necessary (r b u : Prop) (x : crown «rav-nachman-b-yaakov» r b u) : (participant «ittai-the-gittite» = true) ∧
    ((u → r ∧ ¬b) ∧ (¬r → ¬u)) := by
  refine ⟨by decide, ?_⟩
  unfold crown at *
  grind

theorem limits (u : Prop) : (participant «ittai-the-gittite» = true) ∧
    (crown «rav-nachman-b-yaakov» True False u ∧ (crown «rav-nachman-b-yaakov» False True u ↔ ¬u)) := by
  refine ⟨by decide, ?_⟩
  unfold crown at *
  grind

end Talmud.CrownNullification
