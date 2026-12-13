import VerifiedTalmud.Catalog

namespace Talmud.HoofException
open Catalog

/- SOURCE: Chullin 55b:19.
MODELING: Each indicator means an independently sufficient-sized surviving piece of that kind. Isolate the Rav and Yohanan contrast after the unresolved preceding question. -/

def strict (p : Person) (otherHide : Prop) := p=rav ∧ otherHide

def broad (p : Person) (otherHide : Prop) (hoof : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (otherHide ∨ hoof)

theorem onlyHoof (otherHide : Prop) (hoof : Prop) : broad «rabbi-yochanan-b-napacha» otherHide hoof ∧ ¬strict rav otherHide ↔ hoof ∧ ¬otherHide := by
  unfold strict broad at *
  grind

theorem commonFailure (otherHide : Prop) (hoof : Prop) : ¬broad «rabbi-yochanan-b-napacha» otherHide hoof ∧ ¬strict rav otherHide ↔ ¬otherHide ∧ ¬hoof := by
  unfold strict broad at *
  grind

end Talmud.HoofException
