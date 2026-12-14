import VerifiedTalmud.Catalog

namespace Talmud.WitnessOfferingBridge
open Catalog
set_option autoImplicit false

def reply (p : Person) (a f t : Prop) := p=«rabbi-meir» ∧ ((a → f) ∧ (f → ¬t))

theorem disarm (a f t : Prop) (x : reply «rabbi-meir» a f t) (h : a) : f ∧ ¬t := by
  unfold reply at *
  grind

theorem undecided (a t : Prop) : (reply «rabbi-meir» a False t ↔ ¬a) ∧ (reply «rabbi-meir» a True t ↔ ¬t) := by
  unfold reply at *
  grind

end Talmud.WitnessOfferingBridge
