import VerifiedTalmud.Catalog

namespace Talmud.TwoWeeksWithinTwentyFive
open Catalog
set_option autoImplicit false

def span (p : Person) (a b c : Nat) := p=«shmuel-(amora)» ∧ (a≤2 ∧ b≤2 ∧ c≤14)

theorem maximum (a b c : Nat) (h : span «shmuel-(amora)» a b c) : a+7+b+c≤25 ∧ (a+7+b+c=25 ↔ a=2 ∧ b=2 ∧ c=14) := by
  unfold span at *
  grind

theorem short (a b c : Nat) (h : span «shmuel-(amora)» a b c) (k : a+7+b+c=24) : a≥1 ∧ b≥1 ∧ c≥13 := by
  unfold span at *
  grind

end Talmud.TwoWeeksWithinTwentyFive
