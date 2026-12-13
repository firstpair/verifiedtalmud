import VerifiedTalmud.Catalog

namespace Talmud.BeamPositions
open Catalog
set_option autoImplicit false

def permits (p : Person) (b : Prop) := ¬b ∨ p=«rav»

theorem split (b : Prop) : (permits «rav» b ∧ ¬permits «shmuel-(amora)» b) ↔ b := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permits at *
  grind

theorem boundary (b : Prop) (x : permits «shmuel-(amora)» b) : permits «rav» b ∧ ¬permits «shmuel-(amora)» (¬b) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permits at *
  grind

end Talmud.BeamPositions
