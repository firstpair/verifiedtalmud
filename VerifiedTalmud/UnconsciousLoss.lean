import VerifiedTalmud.Catalog

namespace Talmud.UnconsciousLoss
open Catalog

/- SOURCE: Bava Metzia 21b:1–4.
MODELING: Model permission at finding before awareness in the stated cases. The uncontrollable water exception stands apart from despair. -/

def limited (p : Person) (tide : Prop) := p=abaye ∧ tide

def inclusive (p : Person) (mark : Prop) (tide : Prop) := p=rava ∧ (tide ∨ ¬mark)

theorem commonProhibition (mark : Prop) (tide : Prop) : ¬limited abaye tide ∧ ¬inclusive rava mark tide ↔ mark ∧ ¬tide := by
  unfold limited inclusive at *
  grind

theorem disputedClass (mark : Prop) (tide : Prop) : ¬(limited abaye tide ↔ inclusive rava mark tide) ↔ ¬mark ∧ ¬tide := by
  unfold limited inclusive at *
  grind

end Talmud.UnconsciousLoss
