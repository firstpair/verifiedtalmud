import VerifiedTalmud.Catalog

namespace Talmud.RemainingBlood
open Catalog
set_option autoImplicit false

def required (p : Person) (s r : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 0<s ∧ r=0

theorem add (s r k : Nat) (h : required «rabbi-yehudah-b-ilai» s r) : required «rabbi-yehudah-b-ilai» (s+k) r ∧ (required «rabbi-yehudah-b-ilai» s (r+k) ↔ k=0) := by
  unfold required at *
  grind

theorem pool (a b r s : Nat) (h : 0<a) (g : 0<b) : required «rabbi-yehudah-b-ilai» (a+b) (r+s) ↔ required «rabbi-yehudah-b-ilai» a r ∧ required «rabbi-yehudah-b-ilai» b s := by
  unfold required at *
  grind

end Talmud.RemainingBlood
