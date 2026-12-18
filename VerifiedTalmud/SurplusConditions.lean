import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SurplusConditions
open Catalog
set_option autoImplicit false

def caseSplit (p : Person) (s m : Prop) := p=«rav-pappa» ∧ (¬(s ∧ m) ∧ ¬(¬s ∧ ¬m))

def attribution13 : List String := ["המותר", "רבי", "מאיר", "אומר", "הקדש:", "אימת", "קדוש", "רב", "ושמואל", "דאמרי", "תרווייהו", "מותר", "לאחר", "מיתה", "קדוש", "רב", "אדא", "בר", "אהבה", "אמר", "מותר", "מחיים", "קדוש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution13.drop 1).take 4 = ["רבי", "מאיר", "אומר", "הקדש:"]) else
  if p = «rav» then decide ((attribution13.drop 7).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((attribution13.drop 8).take 1 = ["ושמואל"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution13.drop 15).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem limits (s m : Prop) (h : caseSplit «rav-pappa» s m) : (participant «rabbi-meir» = true ∧
     participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((s ↔ ¬m) ∧ (m ↔ ¬s)) := by
  refine ⟨by decide, ?_⟩
  unfold caseSplit at *
  grind

theorem selection (s : Prop) : (participant «rabbi-meir» = true ∧
     participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((caseSplit «rav-pappa» s False ↔ s) ∧ caseSplit «rav-pappa» False True) := by
  refine ⟨by decide, ?_⟩
  unfold caseSplit at *
  grind

end Talmud.SurplusConditions
