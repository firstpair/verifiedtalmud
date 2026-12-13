import VerifiedTalmud.Catalog

namespace Talmud.GoadHeight
open Catalog
set_option autoImplicit false

def height (a b h : Nat) := (a+1=h ∧ b+2=h)

theorem elevation (a b h : Nat) (x : height a b h) : a=b+1 ∧ b<a ∧ ¬height b a h := by
  unfold height at *
  grind

theorem move (a b h k : Nat) (x : height a b h) : height (a+k) (b+k) (h+k) ∧ ¬height a a (h+k) := by
  unfold height at *
  grind

end Talmud.GoadHeight
