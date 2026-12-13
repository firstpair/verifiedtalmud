import VerifiedTalmud.Catalog

namespace Talmud.UncoveredSpan
open Catalog
set_option autoImplicit false

def walk (p : Person) (d : Nat) := p=«rav-huna-b-r-yehoshua» ∧ (d<4)

theorem split (a b : Nat) (h : walk «rav-huna-b-r-yehoshua» a) (x : walk «rav-huna-b-r-yehoshua» b) : a+b≤6 ∧ (¬walk «rav-huna-b-r-yehoshua» (a+b) ↔ 4-a≤b) := by
  unfold walk at *
  grind

theorem edge (a b : Nat) (h : a+b=4) : (walk «rav-huna-b-r-yehoshua» a ∧ walk «rav-huna-b-r-yehoshua» b) ↔ 0<a ∧ 0<b := by
  unfold walk at *
  grind

end Talmud.UncoveredSpan
