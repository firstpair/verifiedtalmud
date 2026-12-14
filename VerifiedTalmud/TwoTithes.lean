import VerifiedTalmud.Catalog

namespace Talmud.TwoTithes
open Catalog

/- SOURCE: Yevamot 74a:6.
MODELING: Represent the proposed two prohibitions by exact lists in a three-category comparison. Produce denotes second tithe of produce and first is the alternative under Meir. -/

def suggested (produce : Prop) (animal : Prop) (first : Prop) := produce ∧ animal ∧ ¬first

def reply (p : Person) (produce : Prop) (animal : Prop) (first : Prop) := p=«rabbi-meir» ∧ produce ∧ first ∧ ¬animal

theorem competingReadings (produce : Prop) (animal : Prop) (first : Prop) : suggested produce animal first ∨ reply «rabbi-meir» produce animal first ↔ produce ∧ ¬(animal ↔ first) := by
  unfold suggested reply at *
  grind

theorem missingInformation  : suggested True True False ∧ reply «rabbi-meir» True False True ∧ ¬suggested True False True := by
  unfold suggested reply at *
  grind

end Talmud.TwoTithes
