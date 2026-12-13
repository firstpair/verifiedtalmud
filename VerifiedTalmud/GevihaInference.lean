import VerifiedTalmud.Catalog

namespace Talmud.GevihaInference
open Catalog

/- SOURCE: Sanhedrin 91a:5.
MODELING: Test the a fortiori inference by making its comparative premise explicit. Ordinary mortality is logically independent. -/

def comparison (p : Person) (firstLife : Prop) (returnLife : Prop) := p=«gevia-ben-pesisa» ∧ (firstLife → returnLife)

theorem contrapositiveCost (firstLife : Prop) (returnLife : Prop) : comparison «gevia-ben-pesisa» firstLife returnLife → ¬returnLife → ¬firstLife := by
  unfold comparison at *
  grind

theorem mortalityCompatible (firstLife : Prop) (returnLife : Prop) (ordinaryDeath : Prop) : ordinaryDeath → firstLife → (comparison «gevia-ben-pesisa» firstLife returnLife ↔ returnLife) := by
  unfold comparison at *
  grind

end Talmud.GevihaInference
