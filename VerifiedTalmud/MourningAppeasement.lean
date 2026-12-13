import VerifiedTalmud.Catalog

namespace Talmud.MourningAppeasement
open Catalog

/- SOURCE: Sanhedrin 20a:8.
MODELING: The Sages distinguish David’s exceptional public appearance from ordinary practice. Test an exception-only explanation of his movement. -/

def account (p : Person) (appease : Prop) (enters : Prop) (regular : Prop) := p=«king-david» ∧ enters ∧ appease ∧ (enters → regular ∨ appease)

theorem ordinaryPracticeUndecided (appease : Prop) (enters : Prop) (regular : Prop) : account «king-david» appease enters regular → account «king-david» appease enters True ∧ account «king-david» appease enters False := by
  unfold account at *
  grind

theorem limitOfInference  : account «king-david» True True False ∧ ¬(∀ a e r, account «king-david» a e r → r) := by
  unfold account
  constructor
  · grind
  · intro h; exact h True True False (by grind)

end Talmud.MourningAppeasement
