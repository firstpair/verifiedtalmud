import VerifiedTalmud.Catalog

namespace Talmud.CaveResidenceTest
open Catalog

/- SOURCE: Eruvin 61b:2–3.
MODELING: Compare literal vacancy with unfitness as the condition for applying Akiva's two-thousand cubit test from the deposit. Model only rejections by that test. -/

def literal (distance : Nat) (inhabited : Prop) := ¬inhabited ∧ 2000<distance

def corrected (distance : Nat) (fit : Prop) := ¬fit ∧ 2000<distance

theorem vacantYetFit (distance : Nat) (inhabited : Prop) (fit : Prop) : literal distance inhabited ∧ ¬corrected distance fit ↔ ¬inhabited ∧ fit ∧ 2000<distance := by
  unfold literal corrected at *
  grind

theorem noReversalUnderOrdinaryOccupancy (distance : Nat) (inhabited : Prop) (fit : Prop) : (inhabited → fit) → corrected distance fit → literal distance inhabited := by
  unfold literal corrected at *
  grind

end Talmud.CaveResidenceTest
