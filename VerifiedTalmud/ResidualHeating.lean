import VerifiedTalmud.Catalog

namespace Talmud.ResidualHeating
open Catalog

/- SOURCE: Pesachim 32a:9–11.
MODELING: Model the proposed benefit comparison for already separated teruma only, with original sanctity as a gate. Use the heat distinction in Akiva’s answer and the competing payment claim for the leaven case only. -/

def valueCase (p : Person) (sanctified : Prop) (edible : Prop) (heat : Prop) := p=Person.akiva ∧ sanctified ∧ (edible ∨ heat)

def compensation (p : Person) (sanctified : Prop) := p=«rabbi-yohanan-b-nuri» ∧ sanctified

theorem unavailableBenefit (sanctified : Prop) (edible : Prop) (heat : Prop) : compensation «rabbi-yohanan-b-nuri» sanctified ∧ ¬valueCase Person.akiva sanctified edible heat ↔ sanctified ∧ ¬edible ∧ ¬heat := by
  unfold valueCase compensation at *
  grind

theorem analogyLimit (sanctified : Prop) (edible : Prop) (heat : Prop) : sanctified → ¬edible → (valueCase Person.akiva sanctified edible heat ↔ heat) := by
  unfold valueCase at *
  grind

end Talmud.ResidualHeating
