import VerifiedTalmud.Catalog

namespace Talmud.ReturnReading
open Catalog
set_option autoImplicit false

def restart (p : Person) (s a b c n : Nat) := p=«rabbi-meir» ∧ n=s+a+b+c ∨ p=«rabbi-yehudah-b-ilai» ∧ n=s

theorem displacement (s a b c x y : Nat) (h : restart «rabbi-meir» s a b c x) (k : restart «rabbi-yehudah-b-ilai» s a b c y) : y≤x ∧ x-y=a+b+c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold restart at *
  grind

theorem equality (s a b c x y : Nat) (h : restart «rabbi-meir» s a b c x) (k : restart «rabbi-yehudah-b-ilai» s a b c y) : x=y ↔ a=0 ∧ b=0 ∧ c=0 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold restart at *
  grind

end Talmud.ReturnReading
