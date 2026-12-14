import VerifiedTalmud.Catalog

namespace Talmud.HouseholdSetup
open Catalog

/- SOURCE: Ketubot 67b:2.
MODELING: Use strict order for readiness before marriage in the charity procedure. No relative order for the provisions themselves is prescribed. -/

def ready (house : Nat) (bed : Nat) (utensils : Nat) (marriage : Nat) := house<marriage ∧ bed<marriage ∧ utensils<marriage

theorem lastProvision (house : Nat) (bed : Nat) (utensils : Nat) (marriage : Nat) : ready house bed utensils marriage ↔ max (max house bed) utensils<marriage := by
  unfold ready
  omega

theorem earliestMarriage (house : Nat) (bed : Nat) (utensils : Nat) (marriage : Nat) : ready house bed utensils marriage → ¬ready house bed utensils (marriage-1) → house+1=marriage ∨ bed+1=marriage ∨ utensils+1=marriage := by
  unfold ready at *
  grind

end Talmud.HouseholdSetup
