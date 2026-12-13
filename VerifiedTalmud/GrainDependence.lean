import VerifiedTalmud.Catalog

namespace Talmud.GrainDependence
open Catalog
set_option autoImplicit false

def linked (p : Person) (w b s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((b → w) ∧ (s → w))

theorem anchor (w b s : Prop) (x : linked «rabbi-yochanan-b-napacha» w b s) (h : b ∨ s) : w ∧ ¬linked «rabbi-yochanan-b-napacha» False b s := by
  unfold linked at *
  grind

theorem reverse (w : Prop) : (linked «rabbi-yochanan-b-napacha» w True False ∧ linked «rabbi-yochanan-b-napacha» w False True ∧ linked «rabbi-yochanan-b-napacha» w False False) ↔ w := by
  unfold linked at *
  grind

end Talmud.GrainDependence
