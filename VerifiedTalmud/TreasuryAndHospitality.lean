import VerifiedTalmud.Catalog

namespace Talmud.TreasuryAndHospitality
open Catalog

/- SOURCE: Sanhedrin 104a:11.
MODELING: Use Rav's hospitality reading and Shmuel's treasury reading as alternative explanations of the phrase. Distinguish exclusivity of interpretation from whether both events could have occurred. -/

def host (p : Person) (hospitality : Prop) := p=rav ∧ hospitality

def storehouse (p : Person) (treasure : Prop) := p=«shmuel-(amora)» ∧ treasure

def single (hospitality : Prop) (treasure : Prop) (exclusive : Prop) := exclusive → ¬(hospitality ∧ treasure)

theorem noInherentFactualConflict (hospitality : Prop) (treasure : Prop) (exclusive : Prop) : host rav hospitality → storehouse «shmuel-(amora)» treasure → (single hospitality treasure exclusive ↔ ¬exclusive) := by
  unfold host storehouse single at *
  grind

theorem forcedDivergenceRequiresExclusion (hospitality : Prop) (treasure : Prop) (exclusive : Prop) : single hospitality treasure exclusive → exclusive → host rav hospitality ∨ storehouse «shmuel-(amora)» treasure → ¬(host rav hospitality ↔ storehouse «shmuel-(amora)» treasure) := by
  unfold host storehouse single at *
  grind

end Talmud.TreasuryAndHospitality
