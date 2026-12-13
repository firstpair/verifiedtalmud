import VerifiedTalmud.Catalog

namespace Talmud.ChildlessnessClause
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:1:13.
MODELING: Model only entitlement through the validated monetary clause. Returned counts the share that this writing alone directs to her father's family. -/

def settled (estate : Nat) (returned : Nat) (clause : Prop) (died : Prop) (children : Prop) := (clause ∧ died ∧ ¬children ∧ returned=estate) ∨ (¬(clause ∧ died ∧ ¬children) ∧ returned=0)

theorem whenEvidenceSuffices (estate : Nat) (returned : Nat) (clause : Prop) (died : Prop) (children : Prop) : settled estate returned clause died children → 0<returned → clause ∧ died ∧ ¬children ∧ returned=estate := by
  unfold settled at *
  grind

theorem zeroReturnAmbiguity (estate : Nat) (returned : Nat) (clause : Prop) (died : Prop) (children : Prop) : settled estate returned clause died children → clause → died → (returned=0 ↔ children ∨ estate=0) := by
  unfold settled at *
  grind

end Talmud.ChildlessnessClause
