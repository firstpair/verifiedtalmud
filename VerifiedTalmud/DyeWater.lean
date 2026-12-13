import VerifiedTalmud.Catalog

namespace Talmud.DyeWater
open Catalog
set_option autoImplicit false

def invalidates (p : Person) (w : Prop) (n : Nat) := p=«rava» ∧ (w ∧ 3≤n)

theorem color (n : Nat) (x : 3≤n) : invalidates «rava» True n ∧ ¬ invalidates «rava» False n := by
  unfold invalidates at *
  grind

theorem infer (a b : Prop) (n : Nat) (x : invalidates «rava» a n) (y : ¬ invalidates «rava» b n) : a ∧ ¬b ∧ 3≤n ∧ ¬ invalidates «rava» b (n+1) := by
  unfold invalidates at *
  grind

end Talmud.DyeWater
