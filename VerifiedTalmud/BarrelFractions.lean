import VerifiedTalmud.Catalog

namespace Talmud.BarrelFractions
open Catalog
set_option autoImplicit false

def deductions (p : Person) (w f a : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (w=5*f ∧ w=6*a)

theorem difference (w f a : Nat) (x : deductions «rabbi-yehudah-b-ilai» w f a) : w=30*(f-a) ∧ f=6*(f-a) := by
  unfold deductions at *
  grind

theorem net (w f a : Nat) (x : deductions «rabbi-yehudah-b-ilai» w f a) : 25*(w-f)=24*(w-a) ∧ (w-f=w-a ↔ w=0) := by
  unfold deductions at *
  grind

end Talmud.BarrelFractions
