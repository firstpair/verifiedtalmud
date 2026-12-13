import VerifiedTalmud.Catalog

namespace Talmud.ClaimantPayments
open Catalog
set_option autoImplicit false

def payments (p : Person) (v n : Nat) (o : Prop) := p=«rabbi-akiva» ∧ (o → n≥5*v)

theorem reserve (v n : Nat) (x : payments «rabbi-akiva» v n True) : n-v≥4*v ∧ (n=v → v=0) := by
  unfold payments at *
  grind

theorem shortfall (v n : Nat) : (payments «rabbi-akiva» v n False ∧ ¬payments «rabbi-akiva» v n True) ↔ n<5*v := by
  unfold payments at *
  grind

end Talmud.ClaimantPayments
