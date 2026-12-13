import VerifiedTalmud.Catalog

namespace Talmud.DeficientMonths
open Catalog
set_option autoImplicit false

def year (p : Person) (f s : Nat) := p=«ulla» ∧ f+s=12 ∧ s≤8

theorem minimum (f s : Nat) (h : year «ulla» f s) : f≥4 ∧ (f=4 ↔ s=8) := by
  unfold year at *
  grind

theorem length (f s : Nat) (h : year «ulla» f s) : 30*f+29*s=348+f ∧ 352≤30*f+29*s := by
  unfold year at *
  grind

end Talmud.DeficientMonths
