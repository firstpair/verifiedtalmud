import VerifiedTalmud.Catalog

namespace Talmud.ExclusiveService
open Catalog

/- SOURCE: Ketubot 60b:11–12.
MODELING: Study the rejected surplus exception in the hiring agreement, not the care of a child. Own and other indicate additional commitments. -/

def strict (own : Prop) (other : Prop) := ¬own ∧ ¬other

def proposal (own : Prop) (other : Prop) (surplus : Prop) := ¬own ∧ (other → surplus)

theorem onlyException (own : Prop) (other : Prop) (surplus : Prop) : proposal own other surplus ∧ ¬strict own other ↔ ¬own ∧ other ∧ surplus := by
  unfold strict proposal at *
  grind

theorem whenSurplusMatters (own : Prop) (other : Prop) (surplus : Prop) : ¬(proposal own other surplus ↔ proposal own other (¬surplus)) ↔ ¬own ∧ other := by
  unfold proposal at *
  grind

end Talmud.ExclusiveService
