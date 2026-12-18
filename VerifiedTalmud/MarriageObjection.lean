import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarriageObjection
open Catalog
set_option autoImplicit false

def question (p : Person) (c g : Prop) := p=«rava» ∧ (c ∨ g)

def attribution16 : List String := ["מתיב", "רב", "יוסף", "(מלכים", "א", "ג,", "א)", "ויתחתן", "שלמה", "את", "בת", "פרעה", "מלך", "מצרים", "גייורי", "גיירה", "והא", "לא", "קבלו", "גרים", "לא", "בימי", "דוד", "ולא", "בימי", "שלמה", "מידי", "הוא", "טעמא", "אלא", "לשולחן", "מלכים"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution16.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «king-solomon» then decide ((attribution16.drop 7).take 2 = ["ויתחתן", "שלמה"]) else
  if p = «pharaohs-daughter-wife-of-solomon» then decide ((attribution16.drop 10).take 2 = ["בת", "פרעה"]) else
  if p = «pharaoh» then decide ((attribution16.drop 12).take 2 = ["מלך", "מצרים"]) else
  if p = «king-david» then decide ((attribution16.drop 21).take 2 = ["בימי", "דוד"]) else
  false

theorem possibility (c g : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «king-solomon» = true ∧
     participant «pharaohs-daughter-wife-of-solomon» = true ∧
     participant «pharaoh» = true ∧
     participant «king-david» = true) ∧
    ((question «rava» c g ∧ ¬c) ↔ g ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold question at *
  grind

theorem objection (c g : Prop) (h : question «rava» c g) (k : ¬g) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «king-solomon» = true ∧
     participant «pharaohs-daughter-wife-of-solomon» = true ∧
     participant «pharaoh» = true ∧
     participant «king-david» = true) ∧
    (c ∧ ¬ question «rava» False g) := by
  refine ⟨by decide, ?_⟩
  unfold question at *
  grind

end Talmud.MarriageObjection
