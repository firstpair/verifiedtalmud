import VerifiedTalmud.Catalog

namespace Talmud.ForgottenContribution
open Catalog
set_option autoImplicit false

def covered (p : Person) (e s f : Prop) := p=«rabbi-meir» ∧ (s ∧ (e ∨ f))

theorem concession (e s : Prop) : (covered «rabbi-meir» e s True ∧ ¬covered «rabbi-meir» e s False) ↔ s ∧ ¬e := by
  unfold covered at *
  grind

theorem asymmetry (e f : Prop) (x : covered «rabbi-meir» e True f) : ¬covered «rabbi-meir» True False f ∧ (¬e → f) := by
  unfold covered at *
  grind

end Talmud.ForgottenContribution
