import VerifiedTalmud.Catalog

namespace Talmud.EliElders
open Catalog

/- SOURCE: Sanhedrin 14a:9.
MODELING: Model Yonatan's nonredundancy inference using only the two proposed senses. AgeExcluded means another verse already supplies the age consequence. Yonatan indexes the unqualified name here. -/

def reading (p : Person) (literal : Prop) (ordination : Prop) := p=«rabbi-yonatan» ∧ (literal ∨ ordination) ∧ ¬(literal ∧ ordination)

def fresh (literal : Prop) (ageExcluded : Prop) := ageExcluded → ¬literal

theorem forcedAlternative (literal : Prop) (ordination : Prop) (ageExcluded : Prop) : reading «rabbi-yonatan» literal ordination → fresh literal ageExcluded → ageExcluded → ordination := by
  unfold reading fresh at *
  grind

theorem independenceOfPremise (ageExcluded : Prop) : ¬ageExcluded → fresh True ageExcluded ∧ fresh False ageExcluded ∧ reading «rabbi-yonatan» True False ∧ reading «rabbi-yonatan» False True := by
  unfold reading fresh at *
  grind

end Talmud.EliElders
