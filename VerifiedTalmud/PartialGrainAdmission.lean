import VerifiedTalmud.Catalog

namespace Talmud.PartialGrainAdmission
open Catalog

/- SOURCE: Shevuot 40a:11–13.
MODELING: Shmuel addresses a double claim with exactly one admission. Compare overlap with the pleaded kinds against the distinct single-claim mismatch. -/

def caseTest (p : Person) (wheat : Prop) (barley : Prop) (admitsWheat : Prop) (admitsBarley : Prop) := p=«shmuel-(amora)» ∧ wheat ∧ barley ∧ ¬(admitsWheat ↔ admitsBarley)

def overlap (wheat : Prop) (barley : Prop) (admitsWheat : Prop) (admitsBarley : Prop) := (wheat ∧ admitsWheat) ∨ (barley ∧ admitsBarley)

theorem oneResidualKind (wheat : Prop) (barley : Prop) (admitsWheat : Prop) (admitsBarley : Prop) : caseTest «shmuel-(amora)» wheat barley admitsWheat admitsBarley → overlap wheat barley admitsWheat admitsBarley ∧ ((wheat ∧ ¬admitsWheat) ∨ (barley ∧ ¬admitsBarley)) := by
  unfold caseTest overlap at *
  grind

theorem addingAClaim (wheat : Prop) (barley : Prop) (admitsWheat : Prop) (admitsBarley : Prop) : wheat → ¬admitsWheat → admitsBarley → (caseTest «shmuel-(amora)» wheat barley admitsWheat admitsBarley ↔ barley) ∧ (overlap wheat barley admitsWheat admitsBarley ↔ barley) := by
  unfold caseTest overlap at *
  grind

end Talmud.PartialGrainAdmission
