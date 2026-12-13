import VerifiedTalmud.Catalog

namespace Talmud.MinorAppendix
open Catalog
set_option autoImplicit false

def appendix (p : Person) (a : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (10≤a+1)

theorem pivotal (a : Nat) : (appendix «rabbi-yehoshua-b-levi» a ∧ a<10) ↔ a=9 := by
  unfold appendix at *
  grind

theorem removal (a : Nat) (x : appendix «rabbi-yehoshua-b-levi» a) : (¬appendix «rabbi-yehoshua-b-levi» (a-1) ↔ a=9) ∧ (appendix «rabbi-yehoshua-b-levi» (a-1) ↔ 10≤a) := by
  unfold appendix at *
  grind

end Talmud.MinorAppendix
