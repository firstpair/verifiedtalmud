import VerifiedTalmud.Catalog

namespace Talmud.InnerCracks
open Catalog
set_option autoImplicit false

def cracks (p : Person) (s i : Nat) := p=«rava» ∧ (0<s → 2≤i)

theorem single (s i : Nat) (h : cracks «rava» s i) (x : i≤1) : s=0 ∧ ¬cracks «rava» (s+1) i := by
  unfold cracks at *
  grind

theorem shared (s : Nat) (x : 1<s) : cracks «rava» s 2 ∧ 2<2*s := by
  unfold cracks at *
  grind

end Talmud.InnerCracks
