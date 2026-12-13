import VerifiedTalmud.Catalog

namespace Talmud.CompanyLeaven
open Catalog
set_option autoImplicit false

def linked (p : Person) (s z m : Prop) := p=«rav-pappa» ∧ s ∨ z ∨ m

theorem member (s z m : Prop) : linked «rav-pappa» s z m ∧ ¬linked «rav-pappa» s z False ↔ m ∧ ¬s ∧ ¬z := by
  unfold linked at *
  grind

theorem union (s z m n : Prop) : linked «rav-pappa» s z (m ∨ n) ↔ linked «rav-pappa» s z m ∨ linked «rav-pappa» s z n := by
  unfold linked at *
  grind

end Talmud.CompanyLeaven
