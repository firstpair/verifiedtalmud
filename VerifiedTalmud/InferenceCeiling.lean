import VerifiedTalmud.Catalog

namespace Talmud.InferenceCeiling
open Catalog

/- SOURCE: Niddah 38b:13–16.
MODELING: Model Eliezer's dayyo objection as a ceiling on inferred relief. Each formulation, if accepted, warrants at least relief from ziva. Neither independently establishes relief from nidda. -/

def cap (p : Person) (nRelief : Prop) := p=Person.eliezer ∧ ¬nRelief

def arguments (zRelief : Prop) (first : Prop) (second : Prop) := (first → zRelief) ∧ (second → zRelief)

theorem twoArgumentsOneLimit (zRelief : Prop) (nRelief : Prop) (first : Prop) (second : Prop) : cap Person.eliezer nRelief → arguments zRelief first second → (first ∨ second) → zRelief ∧ ¬nRelief := by
  unfold cap arguments at *
  grind

theorem reformulationCannotExpand  : arguments True True True ∧ ¬cap Person.eliezer True := by
  unfold cap arguments at *
  grind

end Talmud.InferenceCeiling
