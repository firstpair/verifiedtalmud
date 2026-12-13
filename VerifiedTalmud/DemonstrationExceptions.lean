import VerifiedTalmud.Catalog

namespace Talmud.DemonstrationExceptions
open Catalog

/- SOURCE: Gittin 57b:21.
MODELING: Model only the scope of Rava’s general permission and two exceptions. The second remains unspecified as in the original. -/

def rule (p : Person) (first : Prop) (other : Prop) (permitted : Prop) := p=rava ∧ (permitted ↔ ¬first ∧ ¬other)

def oneException (first : Prop) (permitted : Prop) := permitted ↔ ¬first

theorem missingException (first : Prop) (other : Prop) (permitted : Prop) : rule rava first other permitted → (¬oneException first permitted ↔ other ∧ ¬first) := by
  unfold rule oneException at *
  grind

theorem negativeEvidence (first : Prop) (other : Prop) (permitted : Prop) : rule rava first other permitted → ¬first → (¬permitted ↔ other) := by
  unfold rule at *
  grind

end Talmud.DemonstrationExceptions
