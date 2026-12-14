import VerifiedTalmud.Catalog

namespace Talmud.ShipwreckWitness
open Catalog

/- SOURCE: Yevamot 121a:18–19.
MODELING: Use Gamliel’s later encounter with Akiva as a counterexample to unrestricted inference from wreck to death. Assume the identification is sound. -/

def encounter (observer passenger : Person) (w r d : Prop) := observer=«rabban-gamliel» ∧ passenger=Person.akiva ∧ w ∧ r ∧ (r → ¬d)

theorem counterexample (wreck : Prop) (returned : Prop) (perished : Prop) : encounter «rabban-gamliel» Person.akiva wreck returned perished → ¬(wreck → perished) := by
  unfold encounter at *
  grind

theorem necessaryQualification (wreck : Prop) (returned : Prop) (perished : Prop) : encounter «rabban-gamliel» Person.akiva wreck returned perished → ∀ c : Prop, (wreck ∧ c → perished) → ¬c := by
  unfold encounter at *
  grind

end Talmud.ShipwreckWitness
