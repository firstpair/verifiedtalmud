import VerifiedTalmud.Catalog

namespace Talmud.MyrtleScarcity
open Catalog
set_option autoImplicit false

def myrtle (p : Person) (n : Nat) (f : Prop) := p=«rava» ∧ ((f ∧ 5≤n) ∨ (¬f ∧ 3≤n))

theorem subset (n : Nat) (h : myrtle «rava» n True) : myrtle «rava» n False ∧ 3≤n-2 := by
  unfold myrtle at *
  grind

theorem loss (n : Nat) : (myrtle «rava» n False ∧ ¬myrtle «rava» n True) ↔ n=3 ∨ n=4 := by
  unfold myrtle at *
  grind

end Talmud.MyrtleScarcity
