import VerifiedTalmud.Catalog

namespace Talmud.WineExtremes
open Catalog
set_option autoImplicit false

def rating (p : Person) (r w t : Nat) := p=«rav-chisda» ∧ (r<t ∧ t<w ∧ 1≤r ∧ w≤60)

theorem capacity (r w t : Nat) (h : rating «rav-chisda» r w t) : (t-r-1)+(w-t-1)≤57 := by
  unfold rating at *
  grind

theorem imbalance (r w t : Nat) (h : rating «rav-chisda» r w t) (k : r=1) (l : w=60) : t-r≠w-t ∧ (30≤t-r ∨ 30≤w-t) := by
  unfold rating at *
  grind

end Talmud.WineExtremes
