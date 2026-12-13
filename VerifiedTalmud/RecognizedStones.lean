import VerifiedTalmud.Catalog

namespace Talmud.RecognizedStones
open Catalog

/- SOURCE: Bava Metzia 116b:10–12.
MODELING: Compare charging recognized intact stones to the intact allotment under Abaye with Rava's initial proposed broken allotment. Assume both possible debits fit. -/

def intactDebit (p : Person) (intact : Nat) (broken : Nat) (recognized : Nat) (remainingI : Nat) (remainingB : Nat) := p=abaye ∧ remainingI+recognized=intact ∧ remainingB=broken

def brokenDebit (p : Person) (intact : Nat) (broken : Nat) (recognized : Nat) (remainingI : Nat) (remainingB : Nat) := p=rava ∧ remainingB+recognized=broken ∧ remainingI=intact

theorem conservedCount (intact : Nat) (broken : Nat) (recognized : Nat) (remainingI : Nat) (remainingB : Nat) : intactDebit abaye intact broken recognized remainingI remainingB ∨ brokenDebit rava intact broken recognized remainingI remainingB → remainingI+remainingB+recognized=intact+broken := by
  unfold intactDebit brokenDebit at *
  grind

theorem allocationDifference (intact : Nat) (broken : Nat) (recognized : Nat) (remainingI : Nat) (remainingB : Nat) : 0<recognized → intactDebit abaye intact broken recognized remainingI remainingB ∨ brokenDebit rava intact broken recognized remainingI remainingB → (intactDebit abaye intact broken recognized remainingI remainingB ↔ remainingI<intact) := by
  unfold intactDebit brokenDebit at *
  grind

end Talmud.RecognizedStones
