import VerifiedTalmud.Catalog

namespace Talmud.BoatExplanations
open Catalog

/- SOURCE: Eruvin 42b:18–20.
MODELING: Assume residence at dusk is retained only within the same intact enclosure. Movement means continually being carried beyond the local measure. Compare the two grounds independently. -/

def rabba (p : Person) (acquired : Prop) (breach : Prop) (transfer : Prop) := p=«rabbah-b-nachmani» ∧ acquired ∧ ¬breach ∧ ¬transfer

def zeira (p : Person) (moving : Prop) := p=«rav-zera» ∧ moving

theorem twoPracticalCases (acquired : Prop) (breach : Prop) (transfer : Prop) (moving : Prop) : acquired → moving → (zeira «rav-zera» moving ∧ ¬rabba «rabbah-b-nachmani» acquired breach transfer ↔ breach ∨ transfer) := by
  unfold rabba zeira at *
  grind

theorem independenceOfLoss (acquired : Prop) (breach : Prop) : acquired → ¬breach → (zeira «rav-zera» True ∧ ¬rabba «rabbah-b-nachmani» acquired breach True) ∧ (rabba «rabbah-b-nachmani» acquired breach False ∧ ¬zeira «rav-zera» False) := by
  unfold rabba zeira at *
  grind

end Talmud.BoatExplanations
