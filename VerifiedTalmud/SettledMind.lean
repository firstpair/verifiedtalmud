import VerifiedTalmud.Catalog

namespace Talmud.SettledMind
open Catalog
set_option autoImplicit false

def combining (p : Person) (t s c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c → s) ∧ (t → ¬s))

theorem objection (t s c : Prop) (x : combining «rabbi-yochanan-b-napacha» t s c) (h : t) : ¬c ∧ ¬s := by
  unfold combining at *
  grind

theorem scope (t c : Prop) : (combining «rabbi-yochanan-b-napacha» t True c ∨ combining «rabbi-yochanan-b-napacha» t False c) ↔ ¬(t ∧ c) := by
  unfold combining at *
  grind

end Talmud.SettledMind
