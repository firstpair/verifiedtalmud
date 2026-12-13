import VerifiedTalmud.Catalog

namespace Talmud.ExistingDefilement
open Catalog

/- SOURCE: Sanhedrin 83a:15.
MODELING: Shmuel transmits a distinction between pure and already impure teruma. Isolate this liability test with priesthood and eating fixed. -/

def existingDefilement (p : Person) (priestImpure : Prop) (foodImpure : Prop) := p=«shmuel-(amora)» ∧ (priestImpure ∧ ¬foodImpure)

theorem criterion (priestImpure : Prop) : existingDefilement «shmuel-(amora)» priestImpure False ∧ ¬existingDefilement «shmuel-(amora)» priestImpure True ↔ priestImpure := by
  unfold existingDefilement at *
  grind

theorem consequence (priestImpure : Prop) (foodImpure : Prop) (h : existingDefilement «shmuel-(amora)» priestImpure foodImpure) : ¬existingDefilement «shmuel-(amora)» priestImpure True ∧ ¬foodImpure := by
  unfold existingDefilement at *
  grind

end Talmud.ExistingDefilement
