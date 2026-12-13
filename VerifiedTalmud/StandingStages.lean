import VerifiedTalmud.Catalog

namespace Talmud.StandingStages
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:9:8.
MODELING: Huna requires witnesses to stand while testifying. Abbahu also requires the parties to stand on receiving judgment. Witness and party record posture. -/

def evidence (p : Person) (testifies : Prop) (witness : Prop) := p=«rav-huna» ∧ (testifies → witness)

def decision (p : Person) (verdict : Prop) (party : Prop) := p=«rabbi-abahu» ∧ (verdict → party)

theorem twoStages (testifies : Prop) (witness : Prop) (verdict : Prop) (party : Prop) : testifies → verdict → (evidence «rav-huna» testifies witness ∧ decision «rabbi-abahu» verdict party ↔ witness ∧ party) := by
  unfold evidence decision at *
  grind

theorem independentFailure (testifies : Prop) (witness : Prop) (verdict : Prop) (party : Prop) : evidence «rav-huna» testifies witness → verdict → ¬party → ¬decision «rabbi-abahu» verdict party := by
  unfold evidence decision at *
  grind

end Talmud.StandingStages
