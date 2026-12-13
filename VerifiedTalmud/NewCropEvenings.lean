import VerifiedTalmud.Catalog

namespace Talmud.NewCropEvenings
open Catalog

/- SOURCE: Menachot 68b:7–10.
MODELING: Compare the three thresholds in a single chronological order. Pappa eats first, the study hall waits for morning, and Ravina's father waits until night. Do not identify the school with its head. -/

def first (p : Person) (afterSixteenth : Prop) := p=«rav-pappa» ∧ afterSixteenth

def order (afterSixteenth : Prop) (morningSeventeen : Prop) (afterSeventeen : Prop) := (afterSeventeen → morningSeventeen) ∧ (morningSeventeen → afterSixteenth)

theorem whereTheMiddleDiffers (afterSixteenth : Prop) (morningSeventeen : Prop) (afterSeventeen : Prop) : first «rav-pappa» afterSixteenth → ¬afterSeventeen → (¬(morningSeventeen ↔ first «rav-pappa» afterSixteenth) ↔ (morningSeventeen ↔ afterSeventeen)) := by
  unfold first at *
  grind

theorem forcedUnanimity (afterSixteenth : Prop) (morningSeventeen : Prop) (afterSeventeen : Prop) : order afterSixteenth morningSeventeen afterSeventeen → ((first «rav-pappa» afterSixteenth ↔ afterSeventeen) ↔ ((first «rav-pappa» afterSixteenth ↔ morningSeventeen) ∧ (morningSeventeen ↔ afterSeventeen))) := by
  unfold first order at *
  grind

end Talmud.NewCropEvenings
