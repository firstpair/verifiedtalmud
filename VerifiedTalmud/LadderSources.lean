import VerifiedTalmud.Catalog

namespace Talmud.LadderSources
open Catalog

/- SOURCE: Eruvin 78b:10–12.
MODELING: Compare Rabba's two rulings on the ladder examples with Rav Hisda's reversal by source of the prohibition. Restrict to one operative source. -/

def first (p : Person) (sabbathCause : Prop) (accepted : Prop) := p=«rabbah-b-nachmani» ∧ (accepted ↔ sabbathCause)

def second (p : Person) (otherCause : Prop) (accepted : Prop) := p=«rav-chisda» ∧ (accepted ↔ otherCause)

theorem oppositeTests (sabbathCause : Prop) (otherCause : Prop) (accepted : Prop) : ¬(sabbathCause ↔ otherCause) → (first «rabbah-b-nachmani» sabbathCause accepted ↔ ¬second «rav-chisda» otherCause accepted) := by
  unfold first second at *
  grind

theorem unclassifiedOverlap (sabbathCause : Prop) (otherCause : Prop) (accepted : Prop) : accepted → first «rabbah-b-nachmani» sabbathCause accepted → second «rav-chisda» otherCause accepted → sabbathCause ∧ otherCause := by
  unfold first second at *
  grind

end Talmud.LadderSources
