import VerifiedTalmud.Catalog

namespace Talmud.CivilValuation
open Catalog
set_option autoImplicit false

def valuation (p : Person) (a b c d : Nat) := p=«rav-ashi» ∧ (b≤a ∧ d≤c ∧ a+d=c+b)

theorem agreement (a b c d : Nat) (x : valuation «rav-ashi» a b c d) : a-b=c-d ∧ (a=c ↔ b=d) := by
  unfold valuation at *
  grind

theorem shift (a b c d k : Nat) (x : valuation «rav-ashi» a b c d) : valuation «rav-ashi» (a+k) (b+k) c d ∧ (valuation «rav-ashi» (a+k) b c d ↔ k=0) := by
  unfold valuation at *
  grind

end Talmud.CivilValuation
