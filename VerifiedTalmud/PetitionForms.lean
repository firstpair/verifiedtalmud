import VerifiedTalmud.Catalog

namespace Talmud.PetitionForms
open Catalog
set_option autoImplicit false

def ending (p : Person) (a r : Prop) := (p=«rava» ∨ p=«rav-zera») ∧ (a ↔ ¬r)

theorem agreement (a r t : Prop) (h : ending «rava» a r) (k : ending «rav-zera» a t) : (r ↔ t) ∧ (¬r ↔ a) := by
  have distinct : «rava» ≠ «rav-zera» := by decide
  unfold ending at *
  grind

theorem noUniform (r : Prop) : ¬(ending «rava» True r ∧ ending «rav-zera» False r) ∧ ¬(ending «rav-zera» True r ∧ ending «rava» False r) := by
  have distinct : «rava» ≠ «rav-zera» := by decide
  unfold ending at *
  grind

end Talmud.PetitionForms
