import VerifiedTalmud.Catalog

namespace Talmud.FigTiming
open Catalog
set_option autoImplicit false

def fig (p : Person) (f h t : Nat) := p=«rabbi-chiyya-b-abba» ∧ (f≤t ∧ t<h)

theorem order (f h : Nat) : (fig «rabbi-chiyya-b-abba» f h f ↔ f<h) := by
  unfold fig at *
  grind

theorem ripen (f h t k : Nat) (x : fig «rabbi-chiyya-b-abba» f h t) : ¬ fig «rabbi-chiyya-b-abba» f h (t+k) ↔ h-t≤k := by
  unfold fig at *
  grind

end Talmud.FigTiming
