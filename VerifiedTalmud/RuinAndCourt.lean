import VerifiedTalmud.Catalog

namespace Talmud.RuinAndCourt
open Catalog

/- SOURCE: Eruvin 66b:7–10.
MODELING: Apply Abaye’s qualification to Shmuel only for adjacent or nested courtyards. Represent permission for each venue independently. -/

def shmuel (p : Person) (nested : Prop) (court : Prop) (ruin : Prop) := p=«shmuel-(amora)» ∧ (court ↔ nested) ∧ ¬ruin

def yohanan (p : Person) (court : Prop) (ruin : Prop) := p=«rabbi-yochanan-b-napacha» ∧ court ∧ ruin

theorem discriminatingVenue (nested : Prop) (court : Prop) (ruin : Prop) : nested → shmuel «shmuel-(amora)» nested court ruin → ¬yohanan «rabbi-yochanan-b-napacha» court ruin ∧ yohanan «rabbi-yochanan-b-napacha» court True := by
  unfold shmuel yohanan at *
  grind

theorem recoveringConfiguration (nested : Prop) (court : Prop) (ruin : Prop) : shmuel «shmuel-(amora)» nested court ruin → (court ∧ ¬ruin ↔ nested) := by
  unfold shmuel at *
  grind

end Talmud.RuinAndCourt
