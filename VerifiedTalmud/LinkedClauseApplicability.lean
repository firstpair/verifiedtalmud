import VerifiedTalmud.Catalog

namespace Talmud.LinkedClauseApplicability
open Catalog

/- SOURCE: Sanhedrin 78a:14.
MODELING: Use Rava's paired textual applications to test whether applicability tracks the owner clause or the animal's own condition. Restrict to the two reported cases and formalize only the relation between the clauses. -/

def linked (p : Person) (owner : Prop) (animal : Prop) := p=rava ∧ (owner → animal) ∧ (¬owner → ¬animal)

def alternative (animal : Prop) (animalCondition : Prop) := animal ↔ animalCondition

theorem whenTestsDiverge (owner : Prop) (animal : Prop) (animalCondition : Prop) : linked rava owner animal → (¬alternative animal animalCondition ↔ ¬(owner ↔ animalCondition)) := by
  unfold linked alternative at *
  grind

theorem clauseInformationCanBeRecovered (owner : Prop) (animal : Prop) : linked rava owner animal → ∀ a b : Prop, linked rava a b → ((animal ↔ b) ↔ (owner ↔ a)) := by
  unfold linked at *
  grind

end Talmud.LinkedClauseApplicability
