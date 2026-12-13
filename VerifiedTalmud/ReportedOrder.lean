import VerifiedTalmud.Catalog

namespace Talmud.ReportedOrder
open Catalog
set_option autoImplicit false

def credible (p : Person) (s h : Nat) := p=«abaye» ∧ s<h

theorem order (s h : Nat) (x : s≠h) : ¬credible «abaye» s h ↔ h<s := by
  unfold credible at *
  grind

theorem delay (s h k : Nat) (x : credible «abaye» s h) : credible «abaye» (s+k) h ↔ k<h-s := by
  unfold credible at *
  grind

end Talmud.ReportedOrder
