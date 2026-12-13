import VerifiedTalmud.Catalog

namespace Talmud.EstablishedTrunk
open Catalog

/- SOURCE: Avodah Zarah 48a:2–4.
MODELING: The school’s corrected report concerns revocation after removal of growth. Compare with the rejected idea of a permanent bar when the trunk itself was involved. Consider only the stated acts. -/

def restored (trunk : Prop) (trim : Prop) (removed : Prop) := (trim ∨ trunk) ∧ removed

def permanent (trunk : Prop) (trim : Prop) (removed : Prop) := trim ∧ removed ∧ ¬trunk

theorem disputedClass (trunk : Prop) (trim : Prop) (removed : Prop) : restored trunk trim removed ∧ ¬permanent trunk trim removed ↔ trunk ∧ removed := by
  unfold restored permanent at *
  grind

theorem commonFailure (trunk : Prop) (trim : Prop) (removed : Prop) : trim ∨ trunk → (¬restored trunk trim removed ∧ ¬permanent trunk trim removed ↔ ¬removed) := by
  unfold restored permanent at *
  grind

end Talmud.EstablishedTrunk
