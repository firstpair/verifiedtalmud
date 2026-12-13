import VerifiedTalmud.Catalog

namespace Talmud.FutureWindows
open Catalog
set_option autoImplicit false

def height (p : Person) (h : Nat) := p=«rabbi-meir» ∧ h=200 ∨ p=«rabbi-yehudah-b-ilai» ∧ h=100

theorem gap (h m : Nat) (a : height «rabbi-meir» h) (b : height «rabbi-yehudah-b-ilai» m) : h=2*m ∧ 20<m ∧ 20<h := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold height at *
  grind

theorem deficit (h m : Nat) (a : height «rabbi-meir» h) (b : height «rabbi-yehudah-b-ilai» m) : (h-20)-(m-20)=100 ∧ m-20=80 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold height at *
  grind

end Talmud.FutureWindows
