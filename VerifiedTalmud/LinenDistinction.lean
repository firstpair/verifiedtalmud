import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LinenDistinction
open Catalog
set_option autoImplicit false

def linen (p : Person) (g w a : Prop) := p=«rava» ∧ (g ∧ (¬a ∨ w))

def attribution18 : List String := ["אמר", "רבא", "הני", "שחקי", "דכיתנא", "מעלי", "לבדיקה", "איני", "והא", "תנא", "דבי", "מנשה", "אין", "בודקין", "את", "המטה", "לא", "בעד", "אדום", "ולא", "בעד", "שחור", "ולא", "בפשתן", "אלא", "בפקולין", "או", "בצמר", "נקי", "ורך"]

def participant (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((attribution18.drop 10).take 2 = ["דבי", "מנשה"]) else
  false

theorem split (g w : Prop) : (participant «menasheh-(amora)» = true) ∧
    ((linen «rava» g w False ∧ ¬linen «rava» g w True) ↔ g ∧ ¬w) := by
  refine ⟨by decide, ?_⟩
  unfold linen at *
  grind

theorem common (g w : Prop) : (participant «menasheh-(amora)» = true) ∧
    ((linen «rava» g w False ∧ linen «rava» g w True) ↔ g ∧ w) := by
  refine ⟨by decide, ?_⟩
  unfold linen at *
  grind

end Talmud.LinenDistinction
