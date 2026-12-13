import VerifiedTalmud.Catalog

namespace Talmud.MoneyAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (a m : Prop) := p=«abaye» ∧ a ∧ m

theorem document (a m : Prop) (x : a) : ¬analogy «abaye» a m ↔ ¬m := by
  unfold analogy at *
  grind

theorem independent (a m : Prop) (h : a ∨ m) : ¬analogy «abaye» a m ↔ (a ↔ ¬m) := by
  unfold analogy at *
  grind

end Talmud.MoneyAnalogy
