import VerifiedTalmud.Catalog

namespace Talmud.WisdomReading
open Catalog

/- SOURCE: Sotah 13b:17–18.
MODELING: Take the physical evidence about Moses as excluding loss of mobility, and compare the alternative about words of Torah under a two-reading restriction. -/

def loss (p : Person) (physicallyAble : Prop) (teachingAble : Prop) := p=«moses» ∧ (¬physicallyAble ∨ ¬teachingAble)

theorem remainingReading (physicallyAble : Prop) (teachingAble : Prop) : physicallyAble → (loss «moses» physicallyAble teachingAble ↔ ¬teachingAble) := by
  unfold loss at *
  grind

theorem independentCapacities  : loss «moses» False True ∧ ¬loss «moses» True True := by
  unfold loss at *
  grind

end Talmud.WisdomReading
