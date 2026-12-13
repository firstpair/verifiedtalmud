import VerifiedTalmud.Catalog

namespace Talmud.HiddenCommonFeature
open Catalog

/- SOURCE: Shabbat 28a:5–7.
MODELING: Test the objection addressed to Ashi in whole units. Although the two source thresholds can differ, both are below an olive. Treat each threshold as inclusive. Leave Rava from Barnish distinct from Rava. -/

def objection (firstLimit : Nat) (secondLimit : Nat) (olive : Nat) := firstLimit<olive ∧ secondLimit<olive

def shared (firstLimit : Nat) (secondLimit : Nat) (olive : Nat) (portion : Nat) := firstLimit≤portion ∧ secondLimit≤portion ∧ portion<olive

theorem sharedWitness (firstLimit : Nat) (secondLimit : Nat) (olive : Nat) : objection firstLimit secondLimit olive → shared firstLimit secondLimit olive (max firstLimit secondLimit) := by
  unfold objection shared at *
  grind

theorem necessaryDiscrepancy (firstLimit : Nat) (secondLimit : Nat) (olive : Nat) : (∃ n, shared firstLimit secondLimit olive n) ↔ objection firstLimit secondLimit olive := by
  unfold shared objection
  constructor
  · rintro ⟨n,h⟩; grind
  · intro h; exact ⟨max firstLimit secondLimit, by grind⟩

end Talmud.HiddenCommonFeature
