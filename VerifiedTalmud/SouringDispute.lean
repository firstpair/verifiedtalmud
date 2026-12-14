import VerifiedTalmud.Catalog

namespace Talmud.SouringDispute
open Catalog
set_option autoImplicit false

def extension (p : Person) (c f d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c → d) ∧ (f → d))

theorem first (c f d : Prop) (x : extension «rabbi-yochanan-b-napacha» c f d) (h : f) (y : ¬c) : d ∧ ¬(d ↔ c) := by
  unfold extension at *
  grind

theorem boundary (c f : Prop) : (extension «rabbi-yochanan-b-napacha» c f c ↔ (f → c)) := by
  unfold extension at *
  grind

end Talmud.SouringDispute
