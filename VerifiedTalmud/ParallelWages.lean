import VerifiedTalmud.Catalog

namespace Talmud.ParallelWages
open Catalog
set_option autoImplicit false

def pay (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a=24 ∧ b=48)

theorem combined (a b c d : Nat) (x : pay «rabbi-yehudah-b-ilai» a b) (y : pay «rabbi-yehudah-b-ilai» c d) : b+d=2*(a+c) ∧ b+d-(a+c)=48 := by
  unfold pay at *
  grind

theorem compare (a b c d : Nat) (x : pay «rabbi-yehudah-b-ilai» a b) (y : pay «rabbi-yehudah-b-ilai» c d) : a+c=24+24 ∧ b+d=4*(12+12) := by
  unfold pay at *
  grind

end Talmud.ParallelWages
