import VerifiedTalmud.Catalog

namespace Talmud.FourthNight
open Catalog
set_option autoImplicit false

def countNights (p : Person) (n s : Nat) := p=«abaye» ∧ (n≤3 ∧ s≤1 ∧ n+s=4)

theorem sabbath (n s : Nat) (x : countNights «abaye» n s) : n=3 ∧ s=1 ∧ s<n := by
  unfold countNights at *
  grind

theorem separate (n s k : Nat) (x : countNights «abaye» n s) (h : 0<k) (q : k≤n) : k<n+s ∧ s=1 ∧ ¬countNights «abaye» (n-k) s := by
  unfold countNights at *
  grind

end Talmud.FourthNight
