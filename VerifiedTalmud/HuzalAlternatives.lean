import VerifiedTalmud.Catalog

namespace Talmud.HuzalAlternatives
open Catalog

/- SOURCE: Megillah 5b:17.
MODELING: Test the two dates against both possible wall histories in Asi's uncertain report. The second report asserts a wall. Do not select an Asi generation. -/

def covered (walled : Prop) (early : Prop) (late : Prop) := (walled → late) ∧ (¬walled → early)

theorem necessaryPair (early : Prop) (late : Prop) : covered True early late ∧ covered False early late ↔ early ∧ late := by
  unfold covered at *
  grind

theorem effectOfCertainty (early : Prop) (late : Prop) : covered True early late ∧ ¬covered False early late ↔ late ∧ ¬early := by
  unfold covered at *
  grind

end Talmud.HuzalAlternatives
