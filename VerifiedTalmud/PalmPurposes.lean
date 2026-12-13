import VerifiedTalmud.Catalog

namespace Talmud.PalmPurposes
open Catalog
set_option autoImplicit false

def palms (p : Person) (l a : Nat) := p=«rav-huna» ∧ (0<l ∧ 0<a)

theorem minimum (l a : Nat) (h : palms «rav-huna» l a) : 2≤l+a ∧ (l+a=2 ↔ l=a ∧ a=1) := by
  unfold palms at *
  grind

theorem singular (l a : Nat) (h : l+a=1) : ¬palms «rav-huna» l a ∧ (l=0 ↔ a=1) := by
  unfold palms at *
  grind

end Talmud.PalmPurposes
