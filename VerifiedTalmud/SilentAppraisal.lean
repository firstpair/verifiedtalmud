import VerifiedTalmud.Catalog

namespace Talmud.SilentAppraisal
open Catalog

/- SOURCE: Bava Kamma 58b:16–18.
MODELING: Abaye asks whether silence about sixty can justify different conclusions from the two appraisals. Silence means no express mention in the cited comparison. -/

def uniform (p : Person) (personSilent : Prop) (animalSilent : Prop) (personSixty : Prop) (animalSixty : Prop) := p=abaye ∧ (personSilent → ¬personSixty) ∧ (animalSilent → ¬animalSixty)

def challenge (personSilent : Prop) (animalSilent : Prop) (animalSixty : Prop) := personSilent ∧ animalSilent ∧ animalSixty

theorem counterexampleToSilence (personSilent : Prop) (animalSilent : Prop) (personSixty : Prop) (animalSixty : Prop) : challenge personSilent animalSilent animalSixty → ¬uniform abaye personSilent animalSilent personSixty animalSixty := by
  unfold uniform challenge at *
  grind

theorem limitOfDiscrimination (personSilent : Prop) (animalSilent : Prop) (personSixty : Prop) (animalSixty : Prop) : uniform abaye personSilent animalSilent personSixty animalSixty → personSilent → animalSilent → (personSixty ↔ animalSixty) := by
  unfold uniform at *
  grind

end Talmud.SilentAppraisal
