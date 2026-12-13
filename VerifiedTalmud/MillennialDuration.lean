import VerifiedTalmud.Catalog

namespace Talmud.MillennialDuration
open Catalog
set_option autoImplicit false

def duration (p : Person) (n t : Nat) := p=«rav-ketina» ∧ n=1 ∧ t=6+n ∨ p=«abaye» ∧ n=2 ∧ t=6+n

theorem total (n a t b : Nat) (x : duration «rav-ketina» n t) (y : duration «abaye» a b) : b=t+1 ∧ a=2*n := by
  have distinct : «rav-ketina» ≠ «abaye» := by decide
  unfold duration at *
  grind

theorem sabbath (n t : Nat) (x : duration «rav-ketina» n t ∨ duration «abaye» n t) : (t=7 ↔ n=1) ∧ (n=1 ↔ duration «rav-ketina» n t) := by
  have distinct : «rav-ketina» ≠ «abaye» := by decide
  unfold duration at *
  grind

end Talmud.MillennialDuration
