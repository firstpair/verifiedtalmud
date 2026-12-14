import VerifiedTalmud.Catalog

namespace Talmud.BundleMovement
open Catalog
set_option autoImplicit false

def start (p : Person) (l w d : Prop) := p=«rabi» ∧ ((l ∨ w) ∧ d)

theorem walking (l d : Prop) : (start «rabi» l True d ∧ ¬start «rabi» l False d) ↔ ¬l ∧ d := by
  unfold start at *
  grind

theorem completion (l w : Prop) : (start «rabi» l w True ∧ ¬start «rabi» l w False) ↔ l ∨ w := by
  unfold start at *
  grind

end Talmud.BundleMovement
