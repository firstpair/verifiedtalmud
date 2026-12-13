import VerifiedTalmud.Catalog

namespace Talmud.TranslatedScroll
open Catalog
set_option autoImplicit false

def rescue (p : Person) (a r : Prop) := p=«rav-huna» ∧ (r ↔ a) ∨ p=«rav-chisda» ∧ r

theorem objection (a r : Prop) (x : rescue «rav-chisda» a r) : (¬ rescue «rav-huna» a r ↔ ¬a) ∧ rescue «rav-huna» True r := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold rescue at *
  grind

theorem unreadable (a r : Prop) (x : rescue «rav-huna» a r) (y : ¬r) : ¬a ∧ ¬ rescue «rav-chisda» a r ∧ rescue «rav-chisda» a True := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold rescue at *
  grind

end Talmud.TranslatedScroll
