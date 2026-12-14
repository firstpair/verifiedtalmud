import VerifiedTalmud.Catalog

namespace Talmud.HayAndCarobs
open Catalog

/- SOURCE: Shabbat 155a:8–9.
MODELING: Contrast the two directions of comparison. Each holds texture equal but uses a different anchor. Do not infer the actual texture from equality alone. -/

def reply (p : Person) (hayHard : Prop) (carobHard : Prop) := p=«rav-huna» ∧ carobHard ∧ (hayHard ↔ carobHard)

def challenge (hayHard : Prop) (carobHard : Prop) := ¬hayHard ∧ (hayHard ↔ carobHard)

theorem necessaryAgreement (hayHard : Prop) (carobHard : Prop) : challenge hayHard carobHard ∨ reply «rav-huna» hayHard carobHard ↔ (hayHard ↔ carobHard) := by
  unfold reply challenge at *
  grind

theorem differentAnchors (hayHard : Prop) (carobHard : Prop) : (hayHard ↔ carobHard) → hayHard ∨ carobHard → reply «rav-huna» hayHard carobHard ∧ ¬challenge hayHard carobHard := by
  unfold reply challenge at *
  grind

end Talmud.HayAndCarobs
