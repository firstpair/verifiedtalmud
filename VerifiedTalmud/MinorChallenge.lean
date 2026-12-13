import VerifiedTalmud.Catalog

namespace Talmud.MinorChallenge
open Catalog
set_option autoImplicit false

def claim (p : Person) (m b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (m → ¬b)

theorem challenge (m b : Prop) (h : claim «rabbi-shimon-b-lakish» m b) (x : b) : ¬m ∧ ¬claim «rabbi-shimon-b-lakish» True b := by
  unfold claim at *
  grind

theorem bridge (m b : Prop) (x : claim «rabbi-shimon-b-lakish» m b) (y : b) (r : Prop) (z : r) : ¬(r → m) ∧ ¬(b → m) := by
  unfold claim at *
  grind

end Talmud.MinorChallenge
