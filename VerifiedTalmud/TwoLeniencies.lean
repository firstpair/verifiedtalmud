import VerifiedTalmud.Catalog

namespace Talmud.TwoLeniencies
open Catalog

/- SOURCE: Berakhot 15b:19–20.
MODELING: Yoshiah adopts leniency separately for audibility and enunciation. Model acceptance of each single-defect case, leaving their combination open. -/

def policy (p : Person) (audible : Prop) (precise : Prop) := p=«rabbi-yoshiah» ∧ (audible ∨ precise)

def both (audible : Prop) (precise : Prop) := audible ∧ precise

theorem singleOmission (audible : Prop) (precise : Prop) : policy «rabbi-yoshiah» audible precise ∧ ¬both audible precise ↔ ¬(audible ↔ precise) := by
  unfold policy both at *
  grind

theorem uncoveredCase (audible : Prop) (precise : Prop) : ¬policy «rabbi-yoshiah» audible precise ↔ ¬audible ∧ ¬precise := by
  unfold policy at *
  grind

end Talmud.TwoLeniencies
