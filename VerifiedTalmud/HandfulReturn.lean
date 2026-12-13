import VerifiedTalmud.Catalog

namespace Talmud.HandfulReturn
open Catalog
set_option autoImplicit false

def restore (p : Person) (q s r : Prop) := p=«rav» ∧ (q ∧ (¬s ∨ r))

theorem split (q s : Prop) : (restore «rav» q s True ∧ ¬restore «rav» q s False) ↔ q ∧ s := by
  unfold restore at *
  grind

theorem timing (q r : Prop) : (restore «rav» q False r ∧ ¬restore «rav» q True r) ↔ q ∧ ¬r := by
  unfold restore at *
  grind

end Talmud.HandfulReturn
