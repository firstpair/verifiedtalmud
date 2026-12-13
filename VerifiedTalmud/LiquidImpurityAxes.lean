import VerifiedTalmud.Catalog

namespace Talmud.LiquidImpurityAxes
open Catalog

/- SOURCE: Avodah Zarah 37b:2.
MODELING: Rav reads pure absolutely, Shmuel as excluding transmission only while maintaining impurity of the liquids themselves. -/

def absolute (p : Person) (selfImpure : Prop) (transfers : Prop) := p=rav ∧ ¬selfImpure ∧ ¬transfers

def limited (p : Person) (selfImpure : Prop) (transfers : Prop) := p=«shmuel-(amora)» ∧ selfImpure ∧ ¬transfers

theorem commonPrediction (selfImpure : Prop) (transfers : Prop) : absolute rav selfImpure transfers ∨ limited «shmuel-(amora)» selfImpure transfers ↔ ¬transfers := by
  unfold absolute limited at *
  grind

theorem opposedReadings (selfImpure : Prop) (transfers : Prop) : (absolute rav selfImpure transfers ∨ limited «shmuel-(amora)» selfImpure transfers) → (selfImpure ↔ limited «shmuel-(amora)» selfImpure transfers ∧ ¬absolute rav selfImpure transfers) := by
  unfold absolute limited at *
  grind

end Talmud.LiquidImpurityAxes
