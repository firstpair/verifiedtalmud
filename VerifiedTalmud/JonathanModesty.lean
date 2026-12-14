import VerifiedTalmud.Catalog

namespace Talmud.JonathanModesty
open Catalog
set_option autoImplicit false

def motives (p : Person) (m d : Prop) := p=«jonathan1» ∧ (m ∨ d)

theorem alternative (d : Prop) : (motives «jonathan1» True d ∧ motives «jonathan1» False d) ↔ d := by
  unfold motives at *
  grind

theorem inference (m d : Prop) (h : motives «jonathan1» m d) (a : ¬d) : m ∧ ¬motives «jonathan1» False d := by
  unfold motives at *
  grind

end Talmud.JonathanModesty
