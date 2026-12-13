import VerifiedTalmud.Catalog

namespace Talmud.CommonOfferingsHarvest
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:2:3.
MODELING: Formalize Jonah's harvest objection on a common day. Count gatherers at home and participants in Jerusalem as disjoint. Assume a positive harvest workforce is needed. For the converse, assume that the remaining population can supply the specified delegation. No size for the delegation is inferred. -/

def feasible (p : Person) (population : Nat) (present : Nat) (harvesters : Nat) := p=«rabbi-yonah» ∧ 0<harvesters ∧ present+harvesters≤population

theorem universalAttendanceFails (population : Nat) (present : Nat) (harvesters : Nat) : feasible «rabbi-yonah» population present harvesters → present<population ∧ present≤population-harvesters := by
  unfold feasible at *
  grind

theorem whenDelegationSuffices (population : Nat) (harvesters : Nat) (delegates : Nat) : 0<harvesters → harvesters≤population → (feasible «rabbi-yonah» population delegates harvesters ↔ delegates≤population-harvesters) := by
  unfold feasible at *
  grind

end Talmud.CommonOfferingsHarvest
