import VerifiedTalmud.Catalog

namespace Talmud.AlternatePlacement
open Catalog
set_option autoImplicit false

def analogy (p : Person) (a n : Prop) := p=«rabbi-pedat» ∧ a ∧ n

theorem mismatch (a n : Prop) : ¬analogy «rabbi-pedat» a n ∧ (a ∨ n) ↔ ¬(a ↔ n) := by
  unfold analogy at *
  grind

theorem concord (a n : Prop) (x : a ↔ n) : analogy «rabbi-pedat» a n ↔ a := by
  unfold analogy at *
  grind

end Talmud.AlternatePlacement
