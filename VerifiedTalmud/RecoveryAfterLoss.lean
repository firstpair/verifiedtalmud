import VerifiedTalmud.Catalog

namespace Talmud.RecoveryAfterLoss
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:6:3.
MODELING: Yohanan’s sole exception for reuse as a well-being offering. With loss given, distinguish finding after fulfillment from finding earlier. The Sabbath exemption alone is no test of validity. -/

def eligible (p : Person) (fulfilled : Nat) (foundAt : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (fulfilled<foundAt)

theorem criterion (fulfilled : Nat) (foundAt : Nat) : ¬eligible «rabbi-yochanan-b-napacha» fulfilled foundAt ∧ eligible «rabbi-yochanan-b-napacha» fulfilled (foundAt+1) ↔ fulfilled=foundAt := by
  unfold eligible at *
  grind

theorem consequence (fulfilled : Nat) (foundAt : Nat) (d : Nat) (h : ¬eligible «rabbi-yochanan-b-napacha» fulfilled foundAt) : ¬eligible «rabbi-yochanan-b-napacha» (fulfilled+d) foundAt := by
  unfold eligible at *
  grind

end Talmud.RecoveryAfterLoss
