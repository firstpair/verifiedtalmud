import VerifiedTalmud.Catalog

namespace Talmud.PreparedBeforeShabbat
open Catalog
set_option autoImplicit false

def prepared (p : Person) (d s : Nat) := p=«rabbi-yehudah-b-ilai» ∧ d<s

theorem boundary (d s : Nat) : prepared «rabbi-yehudah-b-ilai» d s ∧ ¬prepared «rabbi-yehudah-b-ilai» (d+1) s ↔ s=d+1 := by
  unfold prepared at *
  grind

theorem extension (d s k : Nat) (h : prepared «rabbi-yehudah-b-ilai» d s) : prepared «rabbi-yehudah-b-ilai» (d+k) s ↔ k<s-d := by
  unfold prepared at *
  grind

end Talmud.PreparedBeforeShabbat
