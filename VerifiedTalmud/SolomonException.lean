import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SolomonException
open Catalog
set_option autoImplicit false

def exampleFits (p : Person) (t s e : Prop) := p=«king-solomon» ∧ (s ∧ (e → ¬s ∧ ¬t))

def attribution15 : List String := ["ופליגא", "דרב", "יוסי", "בר", "חוני", "דאמר", "רב", "יוסי", "בר", "חוני", "בכל", "אדם", "מתקנא", "חוץ", "מבנו", "ותלמידו", "בנו", "משלמה", "ותלמידו", "איבעית", "אימא", "(מלכים", "ב", "ב,", "ט)", "ויהי", "נא", "פי", "שנים", "ברוחך", "אלי", "ואיבעית", "אימא", "(במדבר", "כז,", "כג)", "ויסמוך", "את", "ידיו", "עליו", "ויצוהו"]

def participant (p : Person) : Bool :=
  if p = «rav-yose-bar-honi-sanhedrin» then decide ((attribution15.drop 6).take 4 = ["רב", "יוסי", "בר", "חוני"]) else
  false

theorem son (t s e : Prop) (x : exampleFits «king-solomon» t s e) : (participant «rav-yose-bar-honi-sanhedrin» = true) ∧
    (¬e ∧ exampleFits «king-solomon» (¬t) s e) := by
  refine ⟨by decide, ?_⟩
  unfold exampleFits at *
  grind

theorem independent (t s e : Prop) (x : exampleFits «king-solomon» t s e) : (participant «rav-yose-bar-honi-sanhedrin» = true) ∧
    ((¬(e ↔ ¬t)) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold exampleFits at *
  grind

end Talmud.SolomonException
