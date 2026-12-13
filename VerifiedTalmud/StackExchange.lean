import VerifiedTalmud.Catalog

namespace Talmud.StackExchange
open Catalog
set_option autoImplicit false

def exchange (p : Person) (r t e : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (r<e ∧ t<e)

theorem prior (r t e : Nat) (x : exchange «rabbi-eliezer-b-hyrcanus» r t e) (h : r≤t) : r+1≤e ∧ ¬exchange «rabbi-eliezer-b-hyrcanus» e t r := by
  unfold exchange at *
  grind

theorem shortest (r t e : Nat) (x : exchange «rabbi-eliezer-b-hyrcanus» r t e) (h : r<t) : r+2≤e ∧ (e=r+2 → t=r+1) := by
  unfold exchange at *
  grind

end Talmud.StackExchange
