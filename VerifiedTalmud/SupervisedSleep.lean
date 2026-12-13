import VerifiedTalmud.Catalog

namespace Talmud.SupervisedSleep
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:5:7.
MODELING: Test the two reasons against sleep under another’s supervision. Assume monitoring blocks drifting off, leaving the sufficiency of a short sleep open. -/

def colleagues (watched : Prop) (canDrift : Prop) := ¬canDrift ∨ watched

def ila (p : Person) (briefSuffices : Prop) := p=«rabbi-ila-jerusalem» ∧ ¬briefSuffices

theorem discriminatingCondition (watched : Prop) (canDrift : Prop) (briefSuffices : Prop) : watched → (colleagues watched canDrift ∧ ¬ila «rabbi-ila-jerusalem» briefSuffices ↔ briefSuffices) := by
  unfold colleagues ila at *
  grind

theorem unsuppliedProtection (watched : Prop) (canDrift : Prop) (briefSuffices : Prop) : canDrift → briefSuffices → (¬colleagues watched canDrift ∧ ¬ila «rabbi-ila-jerusalem» briefSuffices ↔ ¬watched) := by
  unfold colleagues ila at *
  grind

end Talmud.SupervisedSleep
