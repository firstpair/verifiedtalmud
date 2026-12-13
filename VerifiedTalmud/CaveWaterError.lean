import VerifiedTalmud.Catalog

namespace Talmud.CaveWaterError
open Catalog

/- SOURCE: Shabbat 14a:5.
MODELING: Abaye and Rava describe different mistaken beliefs about which water is effective. Model allegiance to the proposed causes, not actual efficacy. -/

def joint (p : Person) (cave : Prop) (drawn : Prop) := p=abaye ∧ cave ∧ drawn

def replacement (p : Person) (cave : Prop) (drawn : Prop) := p=rava ∧ ¬cave ∧ drawn

theorem sharedBelief (cave : Prop) (drawn : Prop) : joint abaye cave drawn ∨ replacement rava cave drawn ↔ drawn := by
  unfold joint replacement at *
  grind

theorem displacement (cave : Prop) (drawn : Prop) : joint abaye cave drawn ∨ replacement rava cave drawn → (replacement rava cave drawn ↔ ¬cave) := by
  unfold joint replacement at *
  grind

end Talmud.CaveWaterError
