import VerifiedTalmud.Catalog

namespace Talmud.RemainderScope
open Catalog
set_option autoImplicit false

def position (p : Person) (l e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l → e)

theorem contrast (l e : Prop) (x : position «rabbi-yochanan-b-napacha» l e) (h : ¬e) : ¬l ∧ ¬(¬e → l) := by
  unfold position at *
  grind

theorem twoWays (e : Prop) : (position «rabbi-yochanan-b-napacha» True e ∧ position «rabbi-yochanan-b-napacha» False e) ↔ e := by
  unfold position at *
  grind

end Talmud.RemainderScope
