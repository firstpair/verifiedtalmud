import VerifiedTalmud.Catalog

namespace Talmud.TerminalAttestation
open Catalog
set_option autoImplicit false

def acceptable (c n : Nat) := (c=1 ∧ n=0)

theorem addition (a b : Nat) (x : 0<a+b) : ¬acceptable (1+a) b := by
  unfold acceptable at *
  grind

theorem erasure (a r : Nat) (x : acceptable (1-r+a) 0) (y : 0<a) : r≥1 ∧ a=1 := by
  unfold acceptable at *
  grind

end Talmud.TerminalAttestation
