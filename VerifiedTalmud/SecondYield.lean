import VerifiedTalmud.Catalog

namespace Talmud.SecondYield
open Catalog
set_option autoImplicit false

def early (p : Person) (b e : Nat) (a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((a → b<e))

theorem margin (b e : Nat) (x : early «rabbi-yehudah-b-ilai» b e True) : 0<e-b ∧ b+1≤e ∧ ¬early «rabbi-yehudah-b-ilai» e e True := by
  unfold early at *
  grind

theorem delay (b e k : Nat) (x : early «rabbi-yehudah-b-ilai» b e True) : (early «rabbi-yehudah-b-ilai» (b+k) e True ↔ k<e-b) ∧ early «rabbi-yehudah-b-ilai» (b+k) (e+k) True := by
  unfold early at *
  grind

end Talmud.SecondYield
