import VerifiedTalmud.Catalog

namespace Talmud.WatchingOutcome
open Catalog
set_option autoImplicit false

def waited (p : Person) (r l d : Nat) := p=«rabbi-elazar-b-pedat» ∧ (r<l ∧ l≤d)

theorem order (r l d : Nat) (h : waited «rabbi-elazar-b-pedat» r l d) : r<d ∧ d-r=(l-r)+(d-l) := by
  unfold waited at *
  grind

theorem test (r l d : Nat) (h : waited «rabbi-elazar-b-pedat» r l d) (k : d=r+1) : l=d ∧ l=r+1 := by
  unfold waited at *
  grind

end Talmud.WatchingOutcome
