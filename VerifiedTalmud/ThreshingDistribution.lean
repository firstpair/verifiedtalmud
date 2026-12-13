import VerifiedTalmud.Catalog

namespace Talmud.ThreshingDistribution
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:5:3.
MODELING: Hiyya distinguishes direct shares at the threshing floor from permitted gifts indoors. Hold eligibility for the gift itself fixed. -/

def threshingDistribution (p : Person) (restricted : Prop) (floorGain : Prop) (houseGift : Prop) := p=«rabbi-chiyya» ∧ ((restricted → ¬floorGain) ∧ houseGift)

theorem criterion (restricted : Prop) (floorGain : Prop) (houseGift : Prop) (h : restricted) : threshingDistribution «rabbi-chiyya» restricted floorGain houseGift ↔ houseGift ∧ ¬floorGain := by
  unfold threshingDistribution at *
  grind

theorem consequence (restricted : Prop) (floorGain : Prop) (houseGift : Prop) (h : threshingDistribution «rabbi-chiyya» restricted floorGain houseGift) (g : floorGain) : ¬restricted ∧ houseGift := by
  unfold threshingDistribution at *
  grind

end Talmud.ThreshingDistribution
