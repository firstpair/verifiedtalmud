import VerifiedTalmud.Catalog

namespace Talmud.PressCorner
open Catalog

/- SOURCE: Bava Kamma 27b:6–9.
MODELING: Compare the ordinary pedestrian premise with Rav Pappa's explanation of Rava's particular judgment at the press corner. Watch means an expectation of attention. -/

def general (watch : Prop) (ordinary : Prop) := ordinary → ¬watch

def exceptional (p : Person) (authorized : Prop) (watch : Prop) := p=«rav-pappa» ∧ (authorized → watch)

theorem specificAdjustment (authorized : Prop) (watch : Prop) (ordinary : Prop) : general watch ordinary → exceptional «rav-pappa» authorized watch → authorized → watch ∧ ¬ordinary := by
  unfold general exceptional at *
  grind

theorem missingAuthority (authorized : Prop) (watch : Prop) (ordinary : Prop) : general watch ordinary → exceptional «rav-pappa» authorized watch → ordinary → ¬authorized ∧ ¬watch := by
  unfold general exceptional at *
  grind

end Talmud.PressCorner
