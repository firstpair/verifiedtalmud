import VerifiedTalmud.Catalog

namespace Talmud.SecondaryVesselOil
open Catalog

/- SOURCE: Shabbat 40b:8.
MODELING: Test the three inferences drawn from Rabbi's distinction between the original and secondary vessels. Assume only these factors matter in the observed contrast. -/

def contrast (p : Person) (oilSubject : Prop) (warmingCounts : Prop) (secondCooks : Prop) := p=rabi ∧ oilSubject ∧ warmingCounts ∧ ¬(secondCooks ∧ oilSubject ∧ warmingCounts)

theorem recoveringTheVesselRule (oilSubject : Prop) (warmingCounts : Prop) (secondCooks : Prop) : contrast rabi oilSubject warmingCounts secondCooks → ¬secondCooks := by
  unfold contrast at *
  grind

theorem independentMaterialCondition (oilSubject : Prop) (warmingCounts : Prop) (secondCooks : Prop) : ¬secondCooks → (¬contrast rabi oilSubject warmingCounts secondCooks ↔ ¬oilSubject ∨ ¬warmingCounts) := by
  unfold contrast at *
  grind

end Talmud.SecondaryVesselOil
