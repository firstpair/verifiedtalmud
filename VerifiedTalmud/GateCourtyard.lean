import VerifiedTalmud.Catalog

namespace Talmud.GateCourtyard
open Catalog

/- SOURCE: Yoma 72b:12–13.
MODELING: Use the English interpretation of Yannai’s image and Rava’s warning as a conditional about study without fear. No converse about either loss assumed. -/

def image (p : Person) (studies : Prop) (fear : Prop) := p=«rabbi-yannai» ∧ studies ∧ ¬fear

def warning (p : Person) (studies : Prop) (fear : Prop) (worldlyLoss : Prop) (spiritualLoss : Prop) := p=rava ∧ (studies ∧ ¬fear → worldlyLoss ∧ spiritualLoss)

theorem jointApplication (studies : Prop) (fear : Prop) (worldlyLoss : Prop) (spiritualLoss : Prop) : image «rabbi-yannai» studies fear → warning rava studies fear worldlyLoss spiritualLoss → worldlyLoss ∧ spiritualLoss := by
  unfold image warning at *
  grind

theorem survivingBenefit (studies : Prop) (fear : Prop) (worldlyLoss : Prop) (spiritualLoss : Prop) : studies → warning rava studies fear worldlyLoss spiritualLoss → (¬worldlyLoss ∨ ¬spiritualLoss) → fear := by
  unfold warning at *
  grind

end Talmud.GateCourtyard
