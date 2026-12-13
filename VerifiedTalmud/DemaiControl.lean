import VerifiedTalmud.Catalog

namespace Talmud.DemaiControl
open Catalog

/- SOURCE: Jerusalem Talmud Demai 7:1:2.
MODELING: Reconstruction of Yohanan’s remark. Compare a categorical limitation to demai with a limitation only for produce outside possession. -/

def restricted (doubtful : Prop) := doubtful

def qualified (p : Person) (doubtful : Prop) (possessed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (doubtful ∨ possessed)

theorem homeFigs (doubtful : Prop) (possessed : Prop) : qualified «rabbi-yochanan-b-napacha» doubtful possessed ∧ ¬restricted doubtful ↔ ¬doubtful ∧ possessed := by
  unfold restricted qualified at *
  grind

theorem commonRestriction (doubtful : Prop) (possessed : Prop) : ¬possessed → (qualified «rabbi-yochanan-b-napacha» doubtful possessed ↔ restricted doubtful) := by
  unfold restricted qualified at *
  grind

end Talmud.DemaiControl
