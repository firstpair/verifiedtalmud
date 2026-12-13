import VerifiedTalmud.Catalog

namespace Talmud.PartialArrival
open Catalog
set_option autoImplicit false

def complete (p : Person) (a t : Nat) := p=«rav-huna-b-r-yehoshua» ∧ t≤a

theorem incomplete (a t k : Nat) (a1 : a<t) : complete «rav-huna-b-r-yehoshua» (a+k) t ↔ t-a≤k := by
  unfold complete at *
  grind

theorem missing (t : Nat) (h : 0<t) : ¬complete «rav-huna-b-r-yehoshua» (t-1) t ∧ complete «rav-huna-b-r-yehoshua» t t := by
  unfold complete at *
  grind

end Talmud.PartialArrival
