import VerifiedTalmud.Catalog

namespace Talmud.DailyIncrease
open Catalog
set_option autoImplicit false

def worse (p : Person) (a b : Nat) := p=«rava» ∧ (a<b)

theorem three (a b c : Nat) (h : worse «rava» a b) (k : worse «rava» b c) : worse «rava» a c ∧ a+2≤c := by
  unfold worse at *
  grind

theorem wish (a b c x : Nat) (h : worse «rava» a b) (k : worse «rava» b c) (s : x=a ∨ x=c) : (worse «rava» x b ↔ x=a) ∧ (worse «rava» b x ↔ x=c) := by
  unfold worse at *
  grind

end Talmud.DailyIncrease
