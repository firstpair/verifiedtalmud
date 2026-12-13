import VerifiedTalmud.Catalog

namespace Talmud.SesameIntent
open Catalog

/- SOURCE: Menachot 16b:23–25.
MODELING: The objection to invoking Meir separates a full measure in one intention from a cumulative amount. Use equal positive units, with no attribution of the anonymous outcomes. -/

def sesameIntent (p : Person) (part : Nat) (other : Nat) (threshold : Nat) := p=«rabbi-meir» ∧ (part<threshold ∧ other<threshold ∧ threshold≤part+other)

theorem criterion (part : Nat) (other : Nat) (threshold : Nat) (h : part<threshold ∧ other<threshold) : sesameIntent «rabbi-meir» part other threshold ↔ threshold-part≤other := by
  unfold sesameIntent at *
  grind

theorem consequence (part : Nat) (other : Nat) (threshold : Nat) : sesameIntent «rabbi-meir» part other threshold ↔ sesameIntent «rabbi-meir» other part threshold := by
  unfold sesameIntent at *
  grind

end Talmud.SesameIntent
