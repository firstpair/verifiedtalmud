import VerifiedTalmud.Catalog

namespace Talmud.LossAtAtonement
open Catalog
set_option autoImplicit false

def replacement (p : Person) (o r d : Prop) := p=«rav» ∧ ((d ↔ ¬o ∨ r))

theorem gap (o : Prop) : (replacement «rav» o True True ∧ replacement «rav» o False False) ↔ o := by
  unfold replacement at *
  grind

theorem uncertainty (o d : Prop) : (replacement «rav» o True d ∧ replacement «rav» o False d) ↔ ¬o ∧ d := by
  unfold replacement at *
  grind

end Talmud.LossAtAtonement
