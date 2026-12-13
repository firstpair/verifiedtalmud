import VerifiedTalmud.Catalog

namespace Talmud.OathVesting
open Catalog

/- SOURCE: Bava Metzia 35b:6–7.
MODELING: Compare acquisition on the oath with Abaye’s acquisition at death. Assume the oath is later and other conditions satisfied. -/

def initial (oath : Nat) (query : Nat) := oath≤query

def reply (p : Person) (demise : Nat) (query : Nat) := p=abaye ∧ demise≤query

theorem interveningEntitlement (demise : Nat) (oath : Nat) (query : Nat) : reply abaye demise query ∧ ¬initial oath query ↔ demise≤query ∧ query<oath := by
  unfold initial reply at *
  grind

theorem postponement (demise : Nat) (oath : Nat) (query : Nat) : demise≤oath → (initial oath query ∧ ¬initial (oath+1) query ∧ reply abaye demise query ↔ query=oath) := by
  unfold initial reply at *
  grind

end Talmud.OathVesting
