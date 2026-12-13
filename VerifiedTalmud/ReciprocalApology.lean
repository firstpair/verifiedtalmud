import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalApology
open Catalog
set_option autoImplicit false

def respond (p : Person) (i j : Prop) := p=«rabbi-abba» ∧ (i ∧ j)

theorem change (i j : Prop) : (respond «rabbi-abba» i j ∧ ¬ respond «rabbi-abba» i False) ↔ i ∧ j := by
  unfold respond at *
  grind

theorem oneSide (i j : Prop) : ((i ∨ j) ∧ ¬ respond «rabbi-abba» i j) ↔ ¬(i ↔ j) := by
  unfold respond at *
  grind

end Talmud.ReciprocalApology
