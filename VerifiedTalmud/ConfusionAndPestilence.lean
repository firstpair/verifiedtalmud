import VerifiedTalmud.Catalog

namespace Talmud.ConfusionAndPestilence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:3:2.
MODELING: Use only the closing lexical dispute. Distinguish Rabbi's exclusive gloss from an account allowing confusion as a further sense. -/

def earlier (confusion : Prop) := confusion

def exclusive (p : Person) (confusion : Prop) (pestilence : Prop) := p=rabi ∧ pestilence ∧ ¬confusion

theorem exclusiveGloss (confusion : Prop) (pestilence : Prop) : earlier confusion → ¬exclusive rabi confusion True ∧ ¬exclusive rabi confusion pestilence := by
  unfold earlier exclusive at *
  grind

theorem weakeningExclusivity (confusion : Prop) (pestilence : Prop) : pestilence ∧ ¬exclusive rabi confusion pestilence ↔ confusion ∧ pestilence := by
  unfold exclusive at *
  grind

end Talmud.ConfusionAndPestilence
