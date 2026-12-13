import VerifiedTalmud.Catalog

namespace Talmud.TableLots
open Catalog
set_option autoImplicit false

def equalLots (a b : Nat) := (a=b)

theorem budget (a b t : Nat) (x : equalLots a b) (y : a+b=t) : t=2*a ∧ t=2*b := by
  unfold equalLots at *
  grind

theorem odd (a b k : Nat) (x : a+b=2*k+1) : ¬equalLots a b := by
  unfold equalLots at *
  grind

end Talmud.TableLots
