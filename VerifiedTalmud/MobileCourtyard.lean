import VerifiedTalmud.Catalog

namespace Talmud.MobileCourtyard
open Catalog

/- SOURCE: Gittin 78a:22–23.
MODELING: Compare the sleeping and guarded case with the final restriction answering Rava’s mobility objection. Immobile denotes actual restraint. -/

def initial (asleep : Prop) (guarded : Prop) := asleep ∧ guarded

def qualified (p : Person) (asleep : Prop) (guarded : Prop) (immobile : Prop) := p=rava ∧ asleep ∧ guarded ∧ immobile

theorem rejectedInference (asleep : Prop) (guarded : Prop) (immobile : Prop) : initial asleep guarded ∧ ¬qualified rava asleep guarded immobile ↔ initial asleep guarded ∧ ¬immobile := by
  unfold initial qualified at *
  grind

theorem guardingStillNeeded (asleep : Prop) (guarded : Prop) (immobile : Prop) : asleep → immobile → (qualified rava asleep guarded immobile ↔ guarded) := by
  unfold qualified at *
  grind

end Talmud.MobileCourtyard
