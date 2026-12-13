import VerifiedTalmud.Catalog

namespace Talmud.CoveredFlask
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:20.
MODELING: Compare only the two tests for an uncovered stoppered flask. Tight means excluding the shuttle head. No mechanical implication between tests is assumed. -/

def support (covered : Prop) (stopper : Prop) (lift : Prop) := ¬covered ∧ stopper ∧ lift

def gap (covered : Prop) (stopper : Prop) (tight : Prop) := ¬covered ∧ stopper ∧ tight

theorem disagreementDomain (covered : Prop) (stopper : Prop) (lift : Prop) (tight : Prop) : ¬(support covered stopper lift ↔ gap covered stopper tight) ↔ ¬covered ∧ stopper ∧ ¬(lift ↔ tight) := by
  unfold support gap at *
  grind

theorem proposedBridge (covered : Prop) (stopper : Prop) (lift : Prop) (tight : Prop) : (lift → tight) → (support covered stopper lift → gap covered stopper tight) ∧ (gap covered stopper tight ∧ ¬support covered stopper lift → ¬lift) := by
  unfold support gap at *
  grind

end Talmud.CoveredFlask
