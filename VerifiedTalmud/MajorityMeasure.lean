import VerifiedTalmud.Catalog

namespace Talmud.MajorityMeasure
open Catalog

/- SOURCE: Chullin 45b:14.
MODELING: Rav Huna’s majority test for the outer covering alone. Compare a candidate calculation wrongly pooling additional intact inner units. -/

def threshold (p : Person) (part : Nat) (whole : Nat) := p=«rav-huna» ∧ part≤whole ∧ whole<2*part

theorem poolingEffect (part : Nat) (whole : Nat) (inner : Nat) : threshold «rav-huna» part whole → (¬threshold «rav-huna» part (whole+inner) ↔ 2*part-whole≤inner) := by
  unfold threshold at *
  grind

theorem exactHalf (part : Nat) : part>0 → ¬threshold «rav-huna» part (2*part) ∧ threshold «rav-huna» (part+1) (2*part) := by
  unfold threshold at *
  grind

end Talmud.MajorityMeasure
