import VerifiedTalmud.Catalog

namespace Talmud.CharityEvidenceReading
open Catalog

/- SOURCE: Bava Batra 10b:4.
MODELING: Solomon’s citation of David supplies two consequences of charity. Endurance concerns righteousness rather than duration of the gift. -/

def reading (p : Person) (gives : Prop) (endures : Prop) (honor : Prop) := p=«king-solomon» ∧ (gives → endures ∧ honor)

theorem eitherFailure (gives : Prop) (endures : Prop) (honor : Prop) : reading «king-solomon» gives endures honor → ¬endures ∨ ¬honor → ¬gives := by
  unfold reading at *
  grind

theorem distinctConclusions (gives : Prop) (endures : Prop) (honor : Prop) : (gives → honor) ∧ ¬reading «king-solomon» gives endures honor ↔ gives ∧ honor ∧ ¬endures := by
  unfold reading at *
  grind

end Talmud.CharityEvidenceReading
