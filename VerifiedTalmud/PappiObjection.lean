import VerifiedTalmud.Catalog

namespace Talmud.PappiObjection
open Catalog
set_option autoImplicit false

def reading (p : Person) (l c : Prop) := p=«rav-pappa» ∧ l ∧ ¬c ∨ p=«rav-pappi» ∧ c

theorem contest (l c : Prop) (x : reading «rav-pappa» l c) : ¬ reading «rav-pappi» l c ∧ reading «rav-pappi» l (¬c) := by
  have distinct : «rav-pappa» ≠ «rav-pappi» := by decide
  unfold reading at *
  grind

theorem premise (l c : Prop) (x : reading «rav-pappi» l c) : ¬ reading «rav-pappa» l c ∧ (l → ¬(l → ¬c)) := by
  have distinct : «rav-pappa» ≠ «rav-pappi» := by decide
  unfold reading at *
  grind

end Talmud.PappiObjection
