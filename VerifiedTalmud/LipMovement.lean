import VerifiedTalmud.Catalog

namespace Talmud.LipMovement
open Catalog

/- SOURCE: Sanhedrin 65a:23–24.
MODELING: Rava distinguishes lip movement where the offense depends on the heart. Compare the proposed bodily-motion test with that exception only. -/

def lipMovement (p : Person) (motion : Prop) (heart : Prop) := p=rava ∧ (motion ∧ ¬heart)

theorem criterion (motion : Prop) (heart : Prop) : motion ∧ ¬lipMovement rava motion heart ↔ motion ∧ heart := by
  unfold lipMovement at *
  grind

theorem consequence (heart : Prop) : ¬lipMovement rava False heart ∧ (lipMovement rava True heart ↔ ¬heart) := by
  unfold lipMovement at *
  grind

end Talmud.LipMovement
