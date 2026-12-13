import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousDays
open Catalog
set_option autoImplicit false

def onset (p : Person) (s y : Nat) := p=«rava» ∧ (s=y)

theorem priority (s y k : Nat) (x : onset «rava» s y) : ¬(s≤k ∧ k<y) ∧ ¬(y≤k ∧ k<s) := by
  unfold onset at *
  grind

theorem delay (s y a b : Nat) (x : onset «rava» s y) : (onset «rava» (s+a) (y+b) ↔ a=b) ∧ (s+a<y+b ↔ a<b) := by
  unfold onset at *
  grind

end Talmud.SimultaneousDays
