import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StoredShroud
open Catalog
set_option autoImplicit false

def fringes (p : Person) (w c s : Prop) := p=«shmuel-(amora)» ∧ (w ∧ (c ∨ s))

def attribution17 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "כלי", "קופסא", "חייבין", "בציצית", "ומודה", "שמואל", "בזקן", "שעשאה", "לכבודו", "שפטורה", "מ\"ט", "(דברים", "כב,", "יב)", "אשר", "תכסה", "בה", "אמר", "רחמנא", "האי", "לאו", "לאיכסויי", "עבידא"]

def participant (p : Person) : Bool :=
  if p = «rav-tovi-b-kisna» then decide ((attribution17.drop 1).take 4 = ["רב", "טובי", "בר", "קיסנא"]) else
  false

theorem storage (w c : Prop) : (participant «rav-tovi-b-kisna» = true) ∧
    ((fringes «shmuel-(amora)» w c True ∧ ¬fringes «shmuel-(amora)» w c False) ↔ w ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold fringes at *
  grind

theorem evidence (c w : Prop) (x : fringes «shmuel-(amora)» w c False) : (participant «rav-tovi-b-kisna» = true) ∧
    (fringes «shmuel-(amora)» w False True ∧ ¬fringes «shmuel-(amora)» False c True) := by
  refine ⟨by decide, ?_⟩
  unfold fringes at *
  grind

end Talmud.StoredShroud
