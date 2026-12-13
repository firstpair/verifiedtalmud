import VerifiedTalmud.Catalog

namespace Talmud.TwoAdars
open Catalog
set_option autoImplicit false

def scope (p : Person) (b a : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (b=2 ∧ a=b+2)

theorem increase (b a : Nat) (h : scope «rabbi-yehoshua-b-levi» b a) : a=b+b ∧ a-b=b := by
  unfold scope at *
  grind

theorem merged (b a : Nat) (h : scope «rabbi-yehoshua-b-levi» b a) : b<a-1 ∧ a-1<b+b := by
  unfold scope at *
  grind

end Talmud.TwoAdars
