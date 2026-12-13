import VerifiedTalmud.Catalog

namespace Talmud.ImprovementReturn
open Catalog
set_option autoImplicit false

def settle (p : Person) (a b c : Nat) := p=«rav-sheshet» ∧ (c≤a ∧ c≤b ∧ (c=a ∨ c=b))

theorem gain (a b c : Nat) (h : settle «rav-sheshet» a b c) : b-c=b-a ∧ a-c=a-b := by
  unfold settle at *
  grind

theorem fixed (a b c k : Nat) (h : settle «rav-sheshet» a b c) (y : a≤b) : settle «rav-sheshet» a (b+k) c ∧ b+k-c=b-c+k := by
  unfold settle at *
  grind

end Talmud.ImprovementReturn
