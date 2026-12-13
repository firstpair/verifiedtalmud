import VerifiedTalmud.Catalog

namespace Talmud.AppointmentHalves
open Catalog
set_option autoImplicit false

def divided (p : Person) (a b : Nat) := p=«rebbi-mattaniah» ∧ (a<2 ∧ b<2)

theorem exception (a b : Nat) (h : divided «rebbi-mattaniah» a b) (y : 2≤a+b) : a=1 ∧ b=1 := by
  unfold divided at *
  grind

theorem contrast (a b : Nat) (h : a+b=2) : (¬divided «rebbi-mattaniah» a b ↔ a=0 ∨ b=0) ∧ (a=b ↔ divided «rebbi-mattaniah» a b) := by
  unfold divided at *
  grind

end Talmud.AppointmentHalves
