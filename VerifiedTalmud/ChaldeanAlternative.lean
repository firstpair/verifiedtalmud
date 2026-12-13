import VerifiedTalmud.Catalog

namespace Talmud.ChaldeanAlternative
open Catalog
set_option autoImplicit false

def contrast (p : Person) (m c x : Prop) := p=«ahasuerus» ∧ (¬m ∧ ¬c ∧ x)

theorem third (m c x : Prop) (h : contrast «ahasuerus» m c x) : ¬(m ∨ c) ∧ ¬(x → m ∨ c) := by
  unfold contrast at *
  grind

theorem incomplete (m c x : Prop) (h : contrast «ahasuerus» m c x) (q : Prop) : ((m ∨ c ∨ q) ↔ q) ∧ ((¬m ↔ c) ↔ False) := by
  unfold contrast at *
  grind

end Talmud.ChaldeanAlternative
