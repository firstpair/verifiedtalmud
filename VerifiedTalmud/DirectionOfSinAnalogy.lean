import VerifiedTalmud.Catalog

namespace Talmud.DirectionOfSinAnalogy
open Catalog

/- SOURCE: Pesachim 93b:1–4.
MODELING: Track only the direction of transfer between the two sin clauses. Here is the Paschal clause, there the other clause. A flag means the specified liability is established. The rules describe derivation without asserting both premises. -/

def forward (p : Person) (here : Prop) (there : Prop) := p=rabi ∧ (there → here)

def reverseRule (p : Person) (here : Prop) (there : Prop) := p=«rabbi-natan-habavli» ∧ (here → there)

theorem agreementRequirement (here : Prop) (there : Prop) : forward rabi here there ∧ reverseRule «rabbi-natan-habavli» here there ↔ (here ↔ there) := by
  unfold forward reverseRule at *
  grind

theorem distinguishingPremise (here : Prop) (there : Prop) : here → forward rabi here there ∧ (reverseRule «rabbi-natan-habavli» here there ↔ there) := by
  unfold forward reverseRule at *
  grind

end Talmud.DirectionOfSinAnalogy
