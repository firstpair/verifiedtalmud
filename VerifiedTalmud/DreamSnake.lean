import VerifiedTalmud.Catalog

namespace Talmud.DreamSnake
open Catalog
set_option autoImplicit false

def dream (p : Person) (a b : Nat) := p=«rav-sheshet» ∧ (b=2*a)

theorem distinct (a b : Nat) (x : dream «rav-sheshet» a b) : b=0 ↔ a=0 := by
  unfold dream at *
  grind

theorem difference (a b : Nat) (x : dream «rav-sheshet» a b) (y : 0<a) : a<b ∧ b-a=a := by
  unfold dream at *
  grind

end Talmud.DreamSnake
