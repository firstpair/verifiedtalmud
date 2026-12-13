import VerifiedTalmud.Catalog

namespace Talmud.FringesApart
open Catalog
set_option autoImplicit false

def fringes (p : Person) (a n : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (a≤4 ∧ n=a)

theorem subsetWorks (a n : Nat) (h : fringes «rabbi-yishmael-b-elisha» a n) : (0<n ∧ a≠4) ↔ 1≤a ∧ a≤3 := by
  unfold fringes at *
  grind

theorem increment (a n : Nat) (h : fringes «rabbi-yishmael-b-elisha» a n) (k : a<4) : fringes «rabbi-yishmael-b-elisha» (a+1) (n+1) ∧ (a+1=4 ↔ n=3) := by
  unfold fringes at *
  grind

end Talmud.FringesApart
