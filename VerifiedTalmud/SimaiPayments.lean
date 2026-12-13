import VerifiedTalmud.Catalog

namespace Talmud.SimaiPayments
open Catalog
set_option autoImplicit false

def total (p : Person) (n : Nat) := if p=«yose-b-simai» then 2*n+50 else 0

theorem equal (n : Nat) : total «yose-b-simai» n=100 ↔ n=25 := by
  unfold total at *
  grind

theorem recover (n : Nat) : (total «yose-b-simai» n-50)/2=n := by
  unfold total
  simp

end Talmud.SimaiPayments
