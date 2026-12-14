import VerifiedTalmud.Catalog

namespace Talmud.SolitudeContrast
open Catalog

/- SOURCE: Sanhedrin 104a:14.
MODELING: Represent the contrast in Rava’s report of Yohanan as two uses of the same expression, assuming mutually exclusive contexts. Security marks the promised setting, lament the city's plight. -/

def reading (p : Person) (secure : Prop) (lament : Prop) (alone : Prop) := p=«rabbi-yochanan-b-napacha» ∧ alone ∧ (secure ↔ ¬lament)

theorem noInferenceFromSolitude  : (∃ b : Prop, reading «rabbi-yochanan-b-napacha» True b True) ∧ (∃ b : Prop, reading «rabbi-yochanan-b-napacha» False b True) := by
  unfold reading
  exact ⟨⟨False, by grind⟩, ⟨True, by grind⟩⟩

theorem contextReversal (secure : Prop) (lament : Prop) (alone : Prop) : reading «rabbi-yochanan-b-napacha» secure lament alone → ∀ b : Prop, reading «rabbi-yochanan-b-napacha» b (¬lament) alone ↔ (b ↔ ¬secure) := by
  unfold reading at *
  grind

end Talmud.SolitudeContrast
