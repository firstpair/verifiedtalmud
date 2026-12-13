import VerifiedTalmud.Catalog

namespace Talmud.ProduceReadings
open Catalog
set_option autoImplicit false

def pair (p : Person) (s b : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((s ∨ b) ∧ ¬(s ∧ b))

theorem unspecified (s b : Prop) (h : pair «rabbi-shmuel-b-nahmani» s b) : pair «rabbi-shmuel-b-nahmani» b s ∧ (s ↔ ¬b) := by
  unfold pair at *
  grind

theorem objection (s b : Prop) (h : pair «rabbi-shmuel-b-nahmani» s b) (m : Prop) (k : m → ¬s) (j : m) : b ∧ ¬s := by
  unfold pair at *
  grind

end Talmud.ProduceReadings
