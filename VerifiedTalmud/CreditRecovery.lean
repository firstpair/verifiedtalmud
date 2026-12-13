import VerifiedTalmud.Catalog

namespace Talmud.CreditRecovery
open Catalog

/- SOURCE: Pesachim 113a:9.
MODELING: Represent Pappa's risk of noncollection and poor recovered money by zero receipts or discounted value. Assume a positive face amount and no premium. -/

def risk (p : Person) (face : Nat) (received : Nat) (value : Nat) := p=«rav-pappa» ∧ 0<face ∧ received≤face ∧ ((received=0 ∧ value=0) ∨ value<received)

theorem lossInEitherBranch (face : Nat) (received : Nat) (value : Nat) : risk «rav-pappa» face received value → value<face := by
  unfold risk at *
  grind

theorem separatingLosses (face : Nat) (received : Nat) (value : Nat) : risk «rav-pappa» face received value → face-value=(face-received)+(received-value) := by
  unfold risk at *
  grind

end Talmud.CreditRecovery
