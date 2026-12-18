import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OathObjection
open Catalog
set_option autoImplicit false

def repeatable (p : Person) (v c f : Prop) := p=«shimon-bar-yochai» ∧ (v ∨ ¬c ∨ f)

def attribution11 : List String := ["מתיב", "רב", "המנונא", "השביע", "עליו", "חמשה", "פעמים", "בין", "בפני", "ב\"ד", "ובין", "שלא", "בפני", "בית", "דין", "וכפר", "עליו", "חייב", "על", "כל", "אחת", "ואחת", "ואמר", "ר'", "שמעון", "מה", "טעם", "הואיל", "ויכול", "לחזור", "ולהודות"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-(i)» then decide ((attribution11.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem objection (v c f : Prop) (h : repeatable «shimon-bar-yochai» v c f) (a : ¬v) (b : c) : (participant «rav-hamnuna-(i)» = true) ∧
    (f ∧ ¬ repeatable «shimon-bar-yochai» v c (¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold repeatable at *
  grind

theorem location (v f : Prop) : (participant «rav-hamnuna-(i)» = true) ∧
    ((repeatable «shimon-bar-yochai» v False f ∧ ¬ repeatable «shimon-bar-yochai» v True f) ↔ ¬v ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold repeatable at *
  grind

end Talmud.OathObjection
