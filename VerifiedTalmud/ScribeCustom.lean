import VerifiedTalmud.Catalog

namespace Talmud.ScribeCustom
open Catalog
set_option autoImplicit false

def strict (p : Person) (m a b : Prop) := p=«rav-ashi» ∧ (¬m → a ∧ b) ∧ (m → a ∧ ¬b)

theorem locality (m a b : Prop) (h : strict «rav-ashi» m a b) : (a ↔ True) ∧ (m ↔ ¬b) := by
  unfold strict at *
  grind

theorem concord (m a b : Prop) (h : strict «rav-ashi» m a b) : (a ↔ b) ↔ ¬m := by
  unfold strict at *
  grind

end Talmud.ScribeCustom
