import VerifiedTalmud.Catalog

namespace Talmud.FifthCompartment
open Catalog

/- SOURCE: Sanhedrin 89a:2.
MODELING: Separate the objection that an added item stands apart from Zeira’s exposure requirement. Model only a separately placed fifth item and an initially fit set. -/

def independent (four : Prop) := four

def exposed (p : Person) (four : Prop) (added : Prop) (obstructs : Prop) := p=«rav-zera» ∧ four ∧ ¬(added ∧ obstructs)

theorem whenSeparationFails (four : Prop) (added : Prop) (obstructs : Prop) : independent four ∧ ¬exposed «rav-zera» four added obstructs ↔ four ∧ added ∧ obstructs := by
  unfold independent exposed at *
  grind

theorem missingPhysicalPremise (four : Prop) (added : Prop) (obstructs : Prop) : four → added → (¬exposed «rav-zera» four added obstructs ↔ obstructs) := by
  unfold exposed at *
  grind

end Talmud.FifthCompartment
