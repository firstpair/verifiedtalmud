import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriestlySequence
open Catalog
set_option autoImplicit false

def preservation (p : Person) (m y : Prop) := p=«shmuel-(amora)» ∧ (y → m)

def attribution7 : List String := ["בשלמא", "לרב", "ניחא", "אלא", "לשמואל", "קשיא"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution7.drop 0).take 2 = ["בשלמא", "לרב"]) else
  false

theorem difficulty (m y : Prop) (x : preservation «shmuel-(amora)» m y) (h : ¬m) : (participant «rav» = true) ∧
    (¬y ∧ ¬(¬m → y)) := by
  refine ⟨by decide, ?_⟩
  unfold preservation at *
  grind

theorem amendment (m : Prop) : (participant «rav» = true) ∧
    ((preservation «shmuel-(amora)» m True ∧ preservation «shmuel-(amora)» False False) ↔ m) := by
  refine ⟨by decide, ?_⟩
  unfold preservation at *
  grind

end Talmud.PriestlySequence
