import VerifiedTalmud.Catalog

namespace Talmud.ConditionalBurden
open Catalog

/- SOURCE: Bava Kamma 114b:37.
MODELING: Use Rava’s completed clause only. Proof denotes the collective conditions identified by the English explanation. Leave the unfinished alternative on this side open. -/

def scope (p : Person) (sells : Prop) (proof : Prop) (returnDue : Prop) := p=rava ∧ (sells → returnDue → proof)

theorem withoutEvidence (sells : Prop) (proof : Prop) (returnDue : Prop) : scope rava sells proof returnDue → returnDue → ¬proof → ¬sells := by
  unfold scope at *
  grind

theorem openOutcome (sells : Prop) (proof : Prop) : ¬proof → ((scope rava sells proof True ∧ scope rava sells proof False) ↔ ¬sells) := by
  unfold scope at *
  grind

end Talmud.ConditionalBurden
