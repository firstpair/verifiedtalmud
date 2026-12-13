import VerifiedTalmud.Catalog

namespace Talmud.OralRecovery
open Catalog
set_option autoImplicit false

def recovered (p : Person) (d h : Nat) := if p=«rav-pappa» then min d h else 0

theorem split (d h b : Nat) (x : d≤h+b) : recovered «rav-pappa» d h<d ↔ h<d ∧ d-h≤b := by
  simp [recovered]
  omega

theorem shift (d h b : Nat) (x : h≤d) (y : b≤d-h) : recovered «rav-pappa» d (h+b)=recovered «rav-pappa» d h+b := by
  simp [recovered]
  omega

end Talmud.OralRecovery
