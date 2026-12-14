import VerifiedTalmud.Catalog

namespace Talmud.PairedFoldTradeoff
open Catalog
set_option autoImplicit false

def layout (p : Person) (w f g : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ w=10 ∨ p=«rabbi-meir» ∧ w=12) ∧ w+2*f=20 ∧ 20+g=2*w

theorem trade (w f g : Nat) (h : layout «rabbi-yehudah-b-ilai» w f g ∨ layout «rabbi-meir» w f g) : 4*f+g=20 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold layout at *
  grind

theorem contrast (w f g v a b : Nat) (h : layout «rabbi-yehudah-b-ilai» w f g) (k : layout «rabbi-meir» v a b) : f=a+1 ∧ b=g+4 ∧ g=0 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold layout at *
  grind

end Talmud.PairedFoldTradeoff
