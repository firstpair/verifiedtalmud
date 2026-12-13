import VerifiedTalmud.Catalog

namespace Talmud.SingleLog
open Catalog
set_option autoImplicit false

def logs (p : Person) (n l : Nat) := p=«rabbi-elazar-b-pedat» ∧ (n=l)

theorem pair (n l : Nat) (x : logs «rabbi-elazar-b-pedat» n l) (h : l=2) : n=2 ∧ ¬logs «rabbi-elazar-b-pedat» 1 l := by
  unfold logs at *
  grind

theorem split (n l k : Nat) (h : logs «rabbi-elazar-b-pedat» n l) (x : k≤l) : logs «rabbi-elazar-b-pedat» (n-k) (l-k) ∧ (n-k=0 ↔ k=l) := by
  unfold logs at *
  grind

end Talmud.SingleLog
