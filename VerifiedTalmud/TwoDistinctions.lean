import VerifiedTalmud.Catalog

namespace Talmud.TwoDistinctions
open Catalog

/- SOURCE: Zevachim 10b:19–22.
MODELING: Test the transfer of Abaye’s conclusion against the two cited distinctions. Animal denotes the relevant nonavian class. Compare an unqualified lower placement with a hypothetical rule retaining both objections. -/

def target (p : Person) (lower : Prop) := p=abaye ∧ lower

def rival (atones : Prop) (animal : Prop) (lower : Prop) := lower ↔ ¬atones ∨ ¬animal

theorem bothWitnesses  : rival False True True ∧ rival True False True ∧ target abaye True := by
  unfold target rival at *
  grind

theorem missingIntersection (atones : Prop) (animal : Prop) (lower : Prop) : target abaye lower ∧ ¬rival atones animal lower ↔ lower ∧ atones ∧ animal := by
  unfold target rival at *
  grind

end Talmud.TwoDistinctions
