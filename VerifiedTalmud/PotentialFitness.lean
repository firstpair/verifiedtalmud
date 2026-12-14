import VerifiedTalmud.Catalog

namespace Talmud.PotentialFitness
open Catalog

/- SOURCE: Zevachim 36b:8–9.
MODELING: Test the feature shared in Rava's analogy against the reply that later fitness distinguishes the two cases. No decision on the separate ruling. -/

def parallel (p : Person) (present : Prop) (targetPresent : Prop) := p=rava ∧ ¬present ∧ ¬targetPresent

def reply (future : Prop) (targetFuture : Prop) := future ∧ ¬targetFuture

theorem differentProspects (present : Prop) (future : Prop) (targetPresent : Prop) (targetFuture : Prop) : parallel rava present targetPresent → reply future targetFuture → (present ↔ targetPresent) ∧ ¬(future ↔ targetFuture) := by
  unfold parallel reply at *
  grind

theorem hiddenAssumption (present : Prop) (future : Prop) (targetPresent : Prop) (targetFuture : Prop) : parallel rava present targetPresent → reply future targetFuture → ¬∃ f : Prop → Prop, (f present ↔ future) ∧ (f targetPresent ↔ targetFuture) := by
  unfold parallel reply at *
  grind

end Talmud.PotentialFitness
