import VerifiedTalmud.Catalog

namespace Talmud.DepositObjection
open Catalog
set_option autoImplicit false

def exception (p : Person) (o m : Prop) := p=«rav-huna» ∧ (o ∧ ¬m)

theorem difference (o m : Prop) : (o ∧ ¬exception «rav-huna» o m) ↔ o ∧ m := by
  unfold exception at *
  grind

theorem diagnose (o m n : Prop) (x : exception «rav-huna» o m) (y : ¬exception «rav-huna» o n) : ¬m ∧ n ∧ o := by
  unfold exception at *
  grind

end Talmud.DepositObjection
