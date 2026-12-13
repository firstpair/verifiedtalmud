import VerifiedTalmud.Catalog

namespace Talmud.BrothersSale
open Catalog
set_option autoImplicit false

def sale (p : Person) (a b v : Nat) := p=«rava» ∧ (0<a ∧ 0<b ∧ (v=0 ∨ v=a))

theorem limit (a b v : Nat) (x : sale «rava» a b v) : v<a+b ∧ b≤a+b-v := by
  unfold sale at *
  grind

theorem scope (a b v : Nat) (x : sale «rava» a b v) : (a+b-v=b ↔ v=a) ∧ (b<a+b-v ↔ v=0) := by
  unfold sale at *
  grind

end Talmud.BrothersSale
