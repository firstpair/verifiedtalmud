import VerifiedTalmud.Catalog

namespace Talmud.MinorDivorce
open Catalog
set_option autoImplicit false

def force (p : Person) (m a h : Nat) := p=«rav-huna-b-r-yehoshua» ∧ (0<m ∧ m<a ∧ h=a)

theorem comparison (m a h : Nat) (x : force «rav-huna-b-r-yehoshua» m a h) : 0<m ∧ m<h ∧ 2≤h := by
  unfold force at *
  grind

theorem later (m a h i j : Nat) (x : force «rav-huna-b-r-yehoshua» m a h) (y : i=m ∨ i=a) (z : j=m ∨ j=a) : i<j ↔ i=m ∧ j=a := by
  unfold force at *
  grind

end Talmud.MinorDivorce
