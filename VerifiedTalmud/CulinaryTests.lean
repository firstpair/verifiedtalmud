import VerifiedTalmud.Catalog

namespace Talmud.CulinaryTests
open Catalog
set_option autoImplicit false

def exempt (p : Person) (s r k : Prop) := p=«rav» ∧ ((s ∧ r) ∨ (¬s ∧ ¬k))

theorem difference (r k : Prop) : (exempt «rav» True r k ∧ ¬exempt «rav» False r k) ↔ r ∧ k := by
  unfold exempt at *
  grind

theorem examples (r k : Prop) : (exempt «rav» False r k ∧ ¬exempt «rav» True r k) ↔ ¬r ∧ ¬k := by
  unfold exempt at *
  grind

end Talmud.CulinaryTests
