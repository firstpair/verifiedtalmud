import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DirectionalStipulation
open Catalog
set_option autoImplicit false

def stipulation (p : Person) (e w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((e ∨ w) ∧ ¬(e ∧ w))

def attribution18 : List String := ["ובדרבנן", "מי", "אית", "ליה", "והתני", "איו"]

def participant (p : Person) : Bool :=
  if p = «ayo-eruv» then decide ((attribution18.drop 4).take 2 = ["והתני", "איו"]) else
  false

theorem localize (e w : Prop) (h : stipulation «rabbi-yehudah-b-ilai» e w) : (participant «ayo-eruv» = true) ∧
    ((e ↔ ¬w) ∧ (w ↔ ¬e)) := by
  refine ⟨by decide, ?_⟩
  unfold stipulation at *
  grind

theorem whyBoth (e w : Prop) (a : e ∨ w) : (participant «ayo-eruv» = true) ∧
    ((¬stipulation «rabbi-yehudah-b-ilai» e w ↔ e ∧ w)) := by
  refine ⟨by decide, ?_⟩
  unfold stipulation at *
  grind

end Talmud.DirectionalStipulation
