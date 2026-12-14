import VerifiedTalmud.Catalog

namespace Talmud.PrivateCourtRisk
open Catalog

/- SOURCE: Eruvin 8a:5.
MODELING: Use the nonaligned opening test and Mesharshiya’s additional ownership qualification. Fix the rest of the geometry as eligible and model sole ownership as the location of the redevelopment concern. -/

def geometry (aligned : Prop) := ¬aligned

def guarded (p : Person) (aligned : Prop) (soleOwner : Prop) := p=«rav-mesharshiya» ∧ ¬aligned ∧ ¬soleOwner

theorem protectiveEffect (aligned : Prop) (soleOwner : Prop) : geometry aligned ∧ ¬guarded «rav-mesharshiya» aligned soleOwner ↔ soleOwner ∧ ¬aligned := by
  unfold geometry guarded at *
  grind

theorem ownershipChange (aligned : Prop) : ¬guarded «rav-mesharshiya» aligned True ∧ (guarded «rav-mesharshiya» aligned False ↔ ¬aligned) := by
  unfold guarded at *
  grind

end Talmud.PrivateCourtRisk
