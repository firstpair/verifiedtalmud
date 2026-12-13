import VerifiedTalmud.Catalog

namespace Talmud.OfferingBudget
open Catalog
set_option autoImplicit false

def blocked (p : Person) (best floor : Nat) := p = «shimon-bar-yochai» ∧ best < floor

theorem newRisk (v w n : Nat) : (¬blocked «shimon-bar-yochai» v n ∧ blocked «shimon-bar-yochai» w n) ↔ w<n ∧ n≤v := by
  unfold blocked at *
  grind

theorem someFloor (v w : Nat) : (∃ n, ¬blocked «shimon-bar-yochai» v n ∧ blocked «shimon-bar-yochai» w n) ↔ w < v := by
  simp only [newRisk]
  constructor
  · rintro ⟨n,h,k⟩
    omega
  · exact fun h => ⟨v,h,by omega⟩

end Talmud.OfferingBudget
