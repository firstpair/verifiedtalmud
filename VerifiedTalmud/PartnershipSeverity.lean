import VerifiedTalmud.Catalog

namespace Talmud.PartnershipSeverity
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n t : Prop) := p=«rav-chisda» ∧ n ∨ p=«rava» ∧ t

theorem split (n t : Prop) (a : n → t) : ¬(threshold «rav-chisda» n t ↔ threshold «rava» n t) ↔ t ∧ ¬n := by
  have distinct : «rav-chisda» ≠ «rava» := by decide
  unfold threshold at *
  grind

theorem infer (n t : Prop) (a : n → t) (x : ¬threshold «rava» n t) : ¬threshold «rav-chisda» n t ∧ ¬n := by
  have distinct : «rav-chisda» ≠ «rava» := by decide
  unfold threshold at *
  grind

end Talmud.PartnershipSeverity
