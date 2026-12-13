import VerifiedTalmud.Catalog

namespace Talmud.SunkenSeat
open Catalog
set_option autoImplicit false

def seat (p : Person) (s m a : Prop) := p=«shimon-bar-yochai» ∧ (m ∧ (a ↔ s))

theorem agreement (s m a : Prop) (h : seat «shimon-bar-yochai» s m a) : ((m ↔ a) ↔ s) ∧ (¬s → m ∧ ¬a) := by
  unfold seat at *
  grind

theorem exception (m a : Prop) (x : seat «shimon-bar-yochai» True m a) : ¬seat «shimon-bar-yochai» False m a ∧ seat «shimon-bar-yochai» False m (¬a) := by
  unfold seat at *
  grind

end Talmud.SunkenSeat
