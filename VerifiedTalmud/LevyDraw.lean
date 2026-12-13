import VerifiedTalmud.Catalog

namespace Talmud.LevyDraw
open Catalog
set_option autoImplicit false

def tickets (p : Person) (l f : Nat) := p=«moses» ∧ (l≤22000 ∧ f≤273)

theorem complete (l f : Nat) (x : tickets «moses» l f) (h : l+f=22273) : l=22000 ∧ 5*f=1365 := by
  unfold tickets at *
  grind

theorem forced (l f : Nat) (x : tickets «moses» l f) : (22000<l+f → 0<f) ∧ (f=0 → l+f≤22000) ∧ tickets «moses» 22000 0 := by
  unfold tickets at *
  grind

end Talmud.LevyDraw
