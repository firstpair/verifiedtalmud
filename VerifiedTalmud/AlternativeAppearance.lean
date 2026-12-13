import VerifiedTalmud.Catalog

namespace Talmud.AlternativeAppearance
open Catalog

/- SOURCE: Nazir 28b:6–7.
MODELING: Meir extends annulment to the purity shaving. Contrast the first opinion’s proposed wig solution with Meir's objection to its acceptability. -/

def alternativeAppearance (p : Person) (impure : Prop) (pure : Prop) (wig : Prop) := p=«rabbi-meir» ∧ (impure ∨ (pure ∧ ¬wig))

theorem criterion (impure : Prop) (pure : Prop) : alternativeAppearance «rabbi-meir» impure pure False ∧ ¬alternativeAppearance «rabbi-meir» impure pure True ↔ pure ∧ ¬impure := by
  unfold alternativeAppearance at *
  grind

theorem consequence (impure : Prop) (pure : Prop) : (alternativeAppearance «rabbi-meir» impure pure True ↔ alternativeAppearance «rabbi-meir» impure pure False) ↔ impure ∨ ¬pure := by
  unfold alternativeAppearance at *
  grind

end Talmud.AlternativeAppearance
