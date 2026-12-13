import VerifiedTalmud.Catalog

namespace Talmud.UnassignedDedications
open Catalog

/- SOURCE: Arakhin 29a:2.
MODELING: Compare the two default destinations in the quoted dispute. Hold specified amounts fixed. The generation of Judah ben Beteira remains unresolved. -/

def account (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) := total=maintenance+priests+unspecified

def upkeep (unspecified : Nat) (maintenance : Nat) (temple : Nat) := temple=maintenance+unspecified

def priestly (maintenance : Nat) (temple : Nat) := temple=maintenance

theorem coincidence (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) (temple : Nat) : account unspecified maintenance priests total → (upkeep unspecified maintenance temple ∧ priestly maintenance temple ↔ total=maintenance+priests ∧ temple=maintenance) := by
  unfold account upkeep priestly at *
  grind

theorem residualTransfer (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) (temple : Nat) : account unspecified maintenance priests total → priestly maintenance temple → total-temple=priests+unspecified := by
  unfold account priestly at *
  grind

end Talmud.UnassignedDedications
