import VerifiedTalmud.Catalog

namespace Talmud.VolunteeredOath
open Catalog

/- SOURCE: Gittin 35a:11.
MODELING: Reconstruct Huna's understanding of Rav as making an exception for one who swore spontaneously. Limit the decision to this obstacle to collection. -/

def general (p : Person) (widow : Prop) (blocked : Prop) := p=rav ∧ (widow → blocked)

def reading (p : Person) (widow : Prop) (volunteered : Prop) (blocked : Prop) := p=«rav-huna» ∧ (blocked ↔ widow ∧ ¬volunteered)

theorem pointOfDisagreement (widow : Prop) (volunteered : Prop) (blocked : Prop) : reading «rav-huna» widow volunteered blocked → (¬general rav widow blocked ↔ widow ∧ volunteered) := by
  unfold general reading at *
  grind

theorem noChangeOfClass (widow : Prop) (volunteered : Prop) (blocked : Prop) : reading «rav-huna» widow volunteered blocked → widow → ¬blocked → volunteered ∧ ¬reading «rav-huna» widow False blocked := by
  unfold reading at *
  grind

end Talmud.VolunteeredOath
