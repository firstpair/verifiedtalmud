import VerifiedTalmud.Catalog

namespace Talmud.PaymentBreadth
open Catalog
set_option autoImplicit false

def classes (i o d : Prop) := ((o → ¬i) ∧ (i → d) ∧ (o → d))

theorem proper (i o d : Prop) (x : classes i o d) (h : i) : d ∧ ¬o := by
  unfold classes at *
  grind

theorem gap : classes False False True ∧ ¬classes True True True := by
  unfold classes at *
  grind

end Talmud.PaymentBreadth
