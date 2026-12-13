import VerifiedTalmud.Catalog

namespace Talmud.SharedRoomPrinciple
open Catalog

/- SOURCE: Eruvin 95b:18–20.
MODELING: Contrast a disagreement on the spatial premise with agreement on it and disagreement on Sabbath timing. The latter reading assigns Rabban Gamliel the negative timing answer. -/

def firstView (firstSpace : Prop) (secondSpace : Prop) := ¬firstSpace ∧ secondSpace

def answer (p : Person) (firstSpace : Prop) (secondSpace : Prop) (firstTime : Prop) (secondTime : Prop) := p=«rabban-gamliel» ∧ firstSpace ∧ secondSpace ∧ firstTime ∧ ¬secondTime

theorem incompatibleExplanations (firstSpace : Prop) (secondSpace : Prop) (firstTime : Prop) (secondTime : Prop) : answer «rabban-gamliel» firstSpace secondSpace firstTime secondTime → ¬firstView firstSpace secondSpace := by
  unfold firstView answer at *
  grind

theorem discriminatingPremise (firstSpace : Prop) (secondSpace : Prop) (firstTime : Prop) (secondTime : Prop) : firstView firstSpace secondSpace ∨ answer «rabban-gamliel» firstSpace secondSpace firstTime secondTime → (firstSpace ↔ answer «rabban-gamliel» firstSpace secondSpace firstTime secondTime) ∧ secondSpace := by
  unfold firstView answer at *
  grind

end Talmud.SharedRoomPrinciple
