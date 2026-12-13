import VerifiedTalmud.Catalog

namespace Talmud.WaterReturn
open Catalog
set_option autoImplicit false

def returnRisk (p : Person) (j m r : Nat) := p=«rav» ∧ (j<m ∧ r≤j)

theorem range (j m r : Nat) : returnRisk «rav» j m r ↔ r≤j ∧ j+1≤m := by
  unfold returnRisk at *
  grind

theorem uncertain (j k m r : Nat) (h : j<k) (x : returnRisk «rav» j m r) : (¬ returnRisk «rav» k m r ↔ m≤k) ∧ r<m := by
  unfold returnRisk at *
  grind

end Talmud.WaterReturn
