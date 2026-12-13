import VerifiedTalmud.Catalog

namespace Talmud.MournerGreeting
open Catalog
set_option autoImplicit false

def account (p : Person) (q : Person) (c s g : Prop) := p=«rabbi-yose-b-chalafta» ∧ q=«rabbi-meir» ∧ (c ∨ s → g)

theorem alternatives (c : Prop) : account «rabbi-yose-b-chalafta» «rabbi-meir» c True True ∧ account «rabbi-yose-b-chalafta» «rabbi-meir» True c True ∧ ¬ account «rabbi-yose-b-chalafta» «rabbi-meir» c True False := by
  unfold account at *
  grind

theorem negative (c s : Prop) (x : account «rabbi-yose-b-chalafta» «rabbi-meir» c s False) : ¬c ∧ ¬s ∧ account «rabbi-yose-b-chalafta» «rabbi-meir» c s True := by
  unfold account at *
  grind

end Talmud.MournerGreeting
