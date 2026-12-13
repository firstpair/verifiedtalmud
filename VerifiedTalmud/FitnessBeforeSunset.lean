import VerifiedTalmud.Catalog

namespace Talmud.FitnessBeforeSunset
open Catalog
set_option autoImplicit false

def liable (p : Person) (o f t : Prop) := p=«shimon-bar-yochai» ∧ ((o ∧ ¬t) ∨ (¬o ∧ ¬f))

theorem difference (f t : Prop) : (liable «shimon-bar-yochai» False f t ∧ ¬liable «shimon-bar-yochai» True f t) ↔ t ∧ ¬f := by
  unfold liable at *
  grind

theorem sunset (f t : Prop) (a : f → t) : (liable «shimon-bar-yochai» True f t ↔ liable «shimon-bar-yochai» False f t) ↔ (t → f) := by
  unfold liable at *
  grind

end Talmud.FitnessBeforeSunset
