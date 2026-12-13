import VerifiedTalmud.Catalog

namespace Talmud.ArkFeedingShifts
open Catalog

/- SOURCE: Sanhedrin 108b:19.
MODELING: Use Shem's description of feeding creatures on their own schedules. Needs and services refer to the day and night groups separately. -/

def matched (p : Person) (dayNeed : Prop) (nightNeed : Prop) (dayService : Prop) (nightService : Prop) := p=«shem» ∧ (dayNeed → dayService) ∧ (nightNeed → nightService)

def pooled (dayNeed : Prop) (nightNeed : Prop) (dayService : Prop) (nightService : Prop) := (dayNeed ∨ nightNeed) → dayService ∨ nightService

theorem wrongShift (dayNeed : Prop) (nightNeed : Prop) (dayService : Prop) (nightService : Prop) : pooled dayNeed nightNeed dayService nightService ∧ ¬matched «shem» dayNeed nightNeed dayService nightService ↔ (dayNeed ∧ ¬dayService ∧ nightService) ∨ (nightNeed ∧ ¬nightService ∧ dayService) := by
  unfold matched pooled at *
  grind

theorem continuousWorkload (dayNeed : Prop) (nightNeed : Prop) (dayService : Prop) (nightService : Prop) : dayNeed → nightNeed → (matched «shem» dayNeed nightNeed dayService nightService ↔ dayService ∧ nightService) := by
  unfold matched at *
  grind

end Talmud.ArkFeedingShifts
