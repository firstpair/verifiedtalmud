import VerifiedTalmud.Catalog

namespace Talmud.ServiceByAnother
open Catalog

/- SOURCE: Chullin 29b:1.
MODELING: Test classification as Yom Kippur service using the necessity of the High Priest’s participation as actor. No claim that his participation suffices. -/

def restriction (service : Prop) (other : Prop) (valid : Prop) := service → valid → ¬other

theorem excludedClassification (service : Prop) (other : Prop) (valid : Prop) : restriction service other valid → valid → other → ¬service := by
  unfold restriction at *
  grind

theorem insufficientEvidence (other : Prop) (valid : Prop) : other → ¬valid → restriction True other valid ∧ restriction False other valid := by
  unfold restriction at *
  grind

end Talmud.ServiceByAnother
