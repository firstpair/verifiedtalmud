import VerifiedTalmud.Catalog

namespace Talmud.AssessedCowOwnership
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:4:3.
MODELING: Compare Yehuda's claim of exclusive priestly entitlement with the sages' classification by ownership of the underlying asset. Assume a priest is either sole owner or co-owner in the cases compared. -/

def claim (p : Person) (priestAlone : Prop) := p=«rabbi-yehudah-b-ilai» ∧ priestAlone

def reply (shared : Prop) (priestAlone : Prop) := priestAlone ↔ ¬shared

theorem exclusiveTitle (shared : Prop) (priestAlone : Prop) : claim «rabbi-yehudah-b-ilai» priestAlone ∧ reply shared priestAlone ↔ priestAlone ∧ ¬shared := by
  unfold claim reply at *
  grind

theorem failedFieldParallel (shared : Prop) (priestAlone : Prop) : shared → reply shared priestAlone → ¬claim «rabbi-yehudah-b-ilai» priestAlone ∧ reply False True ∧ claim «rabbi-yehudah-b-ilai» True := by
  unfold claim reply at *
  grind

end Talmud.AssessedCowOwnership
