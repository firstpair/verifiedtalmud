import VerifiedTalmud.Catalog

namespace Talmud.LoafDelay
open Catalog
set_option autoImplicit false

def delay (p : Person) (d b : Prop) := p=«rav-huna» ∧ ((b → d))

theorem loaves (d b : Prop) (x : ¬d) (y : b) : ¬delay «rav-huna» d b ∧ ¬(b ↔ d) := by
  unfold delay at *
  grind

theorem bridge (d b : Prop) (x : ¬delay «rav-huna» d b) (g : Prop) (k : g → delay «rav-huna» d b) : ¬g ∧ b ∧ ¬d := by
  unfold delay at *
  grind

end Talmud.LoafDelay
