import VerifiedTalmud.Catalog

namespace Talmud.RedemptionCoverage
open Catalog
set_option autoImplicit false

def redeem (p : Person) (d v : Nat) := p=«rav-sheshet» ∧ (d≤2*v)

theorem gap (d v : Nat) : (redeem «rav-sheshet» d v ∧ ¬(d≤v)) ↔ v<d ∧ d-v≤v := by
  unfold redeem at *
  grind

theorem critical (d v : Nat) (h : redeem «rav-sheshet» d v) (z : ¬redeem «rav-sheshet» d (v-1)) : d=2*v ∨ d+1=2*v := by
  unfold redeem at *
  grind

end Talmud.RedemptionCoverage
