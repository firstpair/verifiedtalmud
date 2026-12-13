import VerifiedTalmud.Catalog

namespace Talmud.InnerVenue
open Catalog
set_option autoImplicit false

def extension (p : Person) (s c h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ c → h)

theorem limit (s c : Prop) : extension «rabbi-yochanan-b-napacha» s c True ∧ extension «rabbi-yochanan-b-napacha» s c False ↔ ¬s ∨ ¬c := by
  unfold extension at *
  grind

theorem eating (s c h : Prop) (x : extension «rabbi-yochanan-b-napacha» s c h) (a : c) (b : ¬h) : ¬s ∧ extension «rabbi-yochanan-b-napacha» False c True := by
  unfold extension at *
  grind

end Talmud.InnerVenue
