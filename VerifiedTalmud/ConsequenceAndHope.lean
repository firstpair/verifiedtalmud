import VerifiedTalmud.Catalog

namespace Talmud.ConsequenceAndHope
open Catalog

/- SOURCE: Sanhedrin 107a:17.
MODELING: Apply Solomon's analogy to distinguish bearing a consequence from being beyond remedy. Treat complete exclusion as implying a consequence, never as its definition. -/

def warning (p : Person) (wrong : Prop) (consequence : Prop) := p=«king-solomon» ∧ (wrong → consequence)

def stronger (wrong : Prop) (excluded : Prop) := wrong → excluded

theorem remedyRemainsConceivable (wrong : Prop) (consequence : Prop) (excluded : Prop) : warning «king-solomon» wrong consequence ∧ ¬stronger wrong excluded ↔ wrong ∧ consequence ∧ ¬excluded := by
  unfold warning stronger at *
  grind

theorem distinguishingTwoDenials (wrong : Prop) (consequence : Prop) (excluded : Prop) : warning «king-solomon» wrong consequence → wrong → ¬excluded → ¬(excluded ↔ consequence) := by
  unfold warning at *
  grind

end Talmud.ConsequenceAndHope
