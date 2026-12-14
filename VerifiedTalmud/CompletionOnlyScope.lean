import VerifiedTalmud.Catalog

namespace Talmud.CompletionOnlyScope
open Catalog

/- SOURCE: Chullin 29b:7–8.
MODELING: Use Yosef's reported localization. Full denotes the independently decisive outside stage, minor a lesser initial portion with completion inside. Compare the two temporal theories only in these settings. -/

def throughout (full : Prop) (minor : Prop) (liable : Prop) := liable ↔ full ∨ minor

def terminal (full : Prop) (liable : Prop) := liable ↔ full

def common (p : Person) (full : Prop) := p=«rav-yosef-b-chiyya» ∧ full

theorem whyTheFirstCaseCannotDecide (full : Prop) (minor : Prop) (liable : Prop) : common «rav-yosef-b-chiyya» full → (throughout full minor liable ↔ terminal full liable) := by
  unfold throughout terminal common at *
  grind

theorem actualDiscriminator (full : Prop) (minor : Prop) (liable : Prop) : ¬(throughout full minor liable ↔ terminal full liable) ↔ minor ∧ ¬full := by
  unfold throughout terminal at *
  grind

end Talmud.CompletionOnlyScope
