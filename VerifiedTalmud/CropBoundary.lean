import VerifiedTalmud.Catalog

namespace Talmud.CropBoundary
open Catalog

/- SOURCE: Chullin 56b:12.
MODELING: Use Bivi’s criterion for the roof of the crop and the anonymously disputed attribution of its legal analogy. Both reports agree on the analogy. -/

def localization (p : Person) (stretches : Prop) (roof : Prop) := p=«rav-bivi-b-abaye» ∧ (stretches ↔ roof)

def transfer (roof : Prop) (gulletRule : Prop) := roof → gulletRule

theorem applyClassification (stretches : Prop) (roof : Prop) (gulletRule : Prop) : localization «rav-bivi-b-abaye» stretches roof → transfer roof gulletRule → stretches → gulletRule := by
  unfold localization transfer at *
  grind

theorem negativeDiagnostic (stretches : Prop) (roof : Prop) (gulletRule : Prop) : localization «rav-bivi-b-abaye» stretches roof → transfer roof gulletRule → ¬gulletRule → ¬roof ∧ ¬stretches := by
  unfold localization transfer at *
  grind

end Talmud.CropBoundary
