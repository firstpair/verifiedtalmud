import VerifiedTalmud.Catalog

namespace Talmud.OverhangAndCollapse
open Catalog
set_option autoImplicit false

def safe (p : Person) (f d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬f ∨ d)

theorem future (f d : Prop) (k : f) : (safe «rabbi-yochanan-b-napacha» f d ↔ d) ∧ ¬safe «rabbi-yochanan-b-napacha» f False := by
  unfold safe at *
  grind

theorem separation (f d g : Prop) (h : safe «rabbi-yochanan-b-napacha» f d) (x : ¬safe «rabbi-yochanan-b-napacha» f g) : f ∧ d ∧ ¬g := by
  unfold safe at *
  grind

end Talmud.OverhangAndCollapse
