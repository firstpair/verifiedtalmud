import VerifiedTalmud.Catalog

namespace Talmud.SubthresholdRestitution
open Catalog
set_option autoImplicit false

def smallGap (p : Person) (v g u : Nat) := p=«rav-chisda» ∧ (0<g ∧ 6*g<v ∧ u+g=v)

theorem bound (v g u : Nat) (h : smallGap «rav-chisda» v g u) : 5*g<u ∧ 6*u>5*v := by
  unfold smallGap at *
  grind

theorem minimum (v g u : Nat) (h : smallGap «rav-chisda» v g u) : 7≤v ∧ (∀ k : Nat, u+k≥v ↔ g≤k) := by
  unfold smallGap at *
  grind

end Talmud.SubthresholdRestitution
