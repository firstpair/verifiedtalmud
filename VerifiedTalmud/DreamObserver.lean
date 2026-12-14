import VerifiedTalmud.Catalog

namespace Talmud.DreamObserver
open Catalog
set_option autoImplicit false

def account (p : Person) (s o f : Prop) := p=«rav-chisda» ∧ ((s ∨ o) ∧ ¬f)

theorem observer (s o f : Prop) (x : account «rav-chisda» s o f) (y : s → f) : o ∧ ¬s := by
  unfold account at *
  grind

theorem bridge : account «rav-chisda» True False False ∧ account «rav-chisda» False True False := by
  unfold account at *
  grind

end Talmud.DreamObserver
