import VerifiedTalmud.Catalog

namespace Talmud.AppointmentWindow
open Catalog
set_option autoImplicit false

def succession (i a d v r : Nat) := (i≤a ∧ a≤d ∧ d<v ∧ v<r)

theorem gap (i a d v r : Nat) (x : succession i a d v r) : i+2≤r ∧ a<v ∧ i≤d := by
  unfold succession at *
  grind

theorem test (i a d v r k : Nat) (x : succession i a d v r) (y : d≤k) : succession i a k v r ↔ k<v := by
  unfold succession at *
  grind

end Talmud.AppointmentWindow
