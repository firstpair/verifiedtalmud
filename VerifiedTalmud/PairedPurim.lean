import VerifiedTalmud.Catalog

namespace Talmud.PairedPurim
open Catalog
set_option autoImplicit false

def early (p : Person) (a : Nat) := p=«rabbi-helbo» ∧ (11≤a ∧ a+1≤13 ∧ a≠13 ∧ a+1≠13)

theorem unique (a : Nat) (h : early «rabbi-helbo» a) : a+3=14 ∧ a+4=15 := by
  unfold early at *
  grind

theorem role (a : Nat) (h : 11≤a) (k : a+1≤13) : ¬early «rabbi-helbo» a ↔ a+1=13 := by
  unfold early at *
  grind

end Talmud.PairedPurim
