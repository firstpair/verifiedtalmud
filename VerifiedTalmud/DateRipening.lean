import VerifiedTalmud.Catalog

namespace Talmud.DateRipening
open Catalog

/- SOURCE: Shabbat 45b:1.
MODELING: Use the literal restriction attributed to Simeon in the question about dates. Treat the named kinds as distinct from dates. No claim about analogous categories. -/

def restriction (p : Person) (fig : Prop) (raisin : Prop) (excluded : Prop) := p=«shimon-bar-yochai» ∧ (excluded → fig ∨ raisin)

def kinds (fig : Prop) (raisin : Prop) (date : Prop) := date → ¬fig ∧ ¬raisin

theorem dateInference (fig : Prop) (raisin : Prop) (date : Prop) (excluded : Prop) : restriction «shimon-bar-yochai» fig raisin excluded → kinds fig raisin date → date → ¬excluded := by
  unfold restriction kinds at *
  grind

theorem converseLeftOpen (fig : Prop) (raisin : Prop) : fig ∨ raisin → restriction «shimon-bar-yochai» fig raisin True ∧ restriction «shimon-bar-yochai» fig raisin False := by
  unfold restriction at *
  grind

end Talmud.DateRipening
