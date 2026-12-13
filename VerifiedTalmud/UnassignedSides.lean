import VerifiedTalmud.Catalog

namespace Talmud.UnassignedSides
open Catalog

/- SOURCE: Berakhot 61a:7.
MODELING: The two readings are face and tail. Neither is attributed individually. -/

def report (p : Person) (ravFace : Prop) (shmuelFace : Prop) := p=rav ∧ ((ravFace ∧ ¬shmuelFace) ∨ (shmuelFace ∧ ¬ravFace))

theorem symmetricUncertainty (ravFace : Prop) (shmuelFace : Prop) : report rav ravFace shmuelFace ↔ report rav shmuelFace ravFace := by
  unfold report at *
  grind

theorem conditionalAssignment (ravFace : Prop) (shmuelFace : Prop) : report rav ravFace shmuelFace → (ravFace ↔ ¬shmuelFace) := by
  unfold report at *
  grind

end Talmud.UnassignedSides
