import VerifiedTalmud.Catalog

namespace Talmud.FamilyDiscretion
open Catalog
set_option autoImplicit false

def reports (p : Person) (c s t : Nat) := p=«rav-nahman-b-yitzhak» ∧ (s=c ∧ t=2*c)

theorem difference (c s t : Nat) (x : reports «rav-nahman-b-yitzhak» c s t) : t-s=c ∧ (s=t ↔ c=0) := by
  unfold reports at *
  grind

theorem budget (c s t k : Nat) (x : reports «rav-nahman-b-yitzhak» c s t) : (s≤k ∧ k<t ↔ c≤k ∧ k-c<c) := by
  unfold reports at *
  grind

end Talmud.FamilyDiscretion
