import VerifiedTalmud.Catalog

namespace Talmud.ContractCurrency
open Catalog
set_option autoImplicit false

def payment (p : Person) (x y v : Nat) := p=«rav-mesharshiya» ∧ v=min x y ∨ p=«rabban-shimon-b-gamliel-(ii)» ∧ v=x

theorem contrast (x y : Nat) : payment «rabban-shimon-b-gamliel-(ii)» x y x ∧ ¬payment «rav-mesharshiya» x y x ↔ y<x := by
  have distinct : «rav-mesharshiya» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold payment at *
  grind

theorem saving (x y v : Nat) (h : payment «rav-mesharshiya» x y v) : x-v=x-y ∧ v≤x := by
  have distinct : «rav-mesharshiya» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold payment at *
  grind

end Talmud.ContractCurrency
