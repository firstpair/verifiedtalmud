import VerifiedTalmud.Catalog

namespace Talmud.AfflictionInquiry
open Catalog

/- SOURCE: Berakhot 5a:9–12.
MODELING: Model conclusions of the staged inquiry after suffering, with wrong and neglect denoting findings. Preserve the alternative attribution to Rava or Rav Hisda. Separately represent willing acceptance as necessary for divine delight in Rav Huna's exposition, without identifying the two formulations. -/

def inquiry (wrong : Prop) (neglect : Prop) (love : Prop) := (love ↔ ¬wrong ∧ ¬neglect)

def qualification (p : Person) (accepted : Prop) (delight : Prop) := p=«rav-huna» ∧ (delight → accepted)

theorem bothReadings (wrong : Prop) (neglect : Prop) (love : Prop) (accepted : Prop) (delight : Prop) : inquiry wrong neglect love → qualification «rav-huna» accepted delight → love → delight → ¬wrong ∧ ¬neglect ∧ accepted := by
  unfold inquiry qualification at *
  grind

theorem noConverse (wrong : Prop) (neglect : Prop) (love : Prop) : inquiry wrong neglect love → love → qualification «rav-huna» True False ∧ qualification «rav-huna» True True ∧ ¬wrong ∧ ¬neglect := by
  unfold inquiry qualification at *
  grind

end Talmud.AfflictionInquiry
