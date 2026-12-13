import VerifiedTalmud.Catalog

namespace Talmud.RedemptionRoles
open Catalog

/- SOURCE: Yoma 50b:5.
MODELING: In Yohanan’s distinction the dedicator adds the fifth upon redemption and the beneficiary controls substitution. Label actors by local indices. -/

def allocation (p : Person) (donor : Nat) (recipient : Nat) (fifth : Nat) (exchange : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (fifth=donor ∧ exchange=recipient)

theorem criterion (donor : Nat) (recipient : Nat) (fifth : Nat) (exchange : Nat) (h : allocation «rabbi-yochanan-b-napacha» donor recipient fifth exchange) : fifth=exchange ↔ donor=recipient := by
  unfold allocation at *
  grind

theorem consequence (donor : Nat) (recipient : Nat) (fifth : Nat) (exchange : Nat) (h : allocation «rabbi-yochanan-b-napacha» donor recipient fifth exchange) : allocation «rabbi-yochanan-b-napacha» recipient donor fifth exchange ↔ donor=recipient := by
  unfold allocation at *
  grind

end Talmud.RedemptionRoles
