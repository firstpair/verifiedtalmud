import VerifiedTalmud.Catalog

namespace Talmud.JobSignals
open Catalog
set_option autoImplicit false

def signals (p : Person) (c t : Prop) := p=«job-of-uz» ∧ (c ∨ t)

theorem distinguish (c t : Prop) (x : signals «job-of-uz» c t) : (¬signals «job-of-uz» False t ↔ c ∧ ¬t) ∧ (¬signals «job-of-uz» c False ↔ t ∧ ¬c) := by
  unfold signals at *
  grind

theorem same (c t : Prop) (f : Prop → Prop) (y : f (signals «job-of-uz» True False) ↔ c) : (f (signals «job-of-uz» False True) ↔ t) ↔ (c ↔ t) := by
  unfold signals at *
  grind

end Talmud.JobSignals
