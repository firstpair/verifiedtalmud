import VerifiedTalmud.Catalog

namespace Talmud.IncenseAndFrequency
open Catalog

/- SOURCE: Yoma 26a:4–5.
MODELING: Model Pappa's objection as an inference from mention near the blessing, and Abaye's answer as requiring infrequency as well. This models a proposed inference, not actual enrichment. -/

def broad (p : Person) (quoted : Prop) (blessing : Prop) := p=«rav-pappa» ∧ (quoted → blessing)

def narrow (p : Person) (quoted : Prop) (rare : Prop) (blessing : Prop) := p=abaye ∧ (quoted ∧ rare → blessing)

theorem asymmetricImplication (quoted : Prop) (rare : Prop) (blessing : Prop) : (broad «rav-pappa» quoted blessing → narrow abaye quoted rare blessing) ∧ (narrow abaye quoted rare blessing ∧ ¬broad «rav-pappa» quoted blessing ↔ quoted ∧ ¬rare ∧ ¬blessing) := by
  unfold broad narrow at *
  grind

theorem comparableRareRites (quoted : Prop) (rare : Prop) (blessing : Prop) : rare → (broad «rav-pappa» quoted blessing ↔ narrow abaye quoted rare blessing) := by
  unfold broad narrow at *
  grind

end Talmud.IncenseAndFrequency
