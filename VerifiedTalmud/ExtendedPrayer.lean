import VerifiedTalmud.Catalog

namespace Talmud.ExtendedPrayer
open Catalog

/- SOURCE: Yoma 53b:9.
MODELING: Model the colleagues' vote as later than the outset and earlier than their attempted entry, simultaneous with emergence. Do not assert a standard duration. -/

def incident (start : Nat) (vote : Nat) (entry : Nat) (exitTime : Nat) := start<vote ∧ vote<entry ∧ entry=exitTime

theorem earlyConcern (start : Nat) (vote : Nat) (entry : Nat) (exitTime : Nat) : incident start vote entry exitTime → start+1≤vote ∧ vote<exitTime := by
  unfold incident at *
  grind

theorem preventingOverlap (start : Nat) (vote : Nat) (entry : Nat) (exitTime : Nat) : incident start vote entry exitTime → ((∃ t : Nat, vote<t ∧ t<entry) ↔ vote+2≤exitTime) := by
  unfold incident
  intro h
  constructor
  · grind
  · intro g; exact ⟨vote+1, by grind⟩

end Talmud.ExtendedPrayer
