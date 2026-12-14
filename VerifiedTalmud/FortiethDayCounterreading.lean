import VerifiedTalmud.Catalog

namespace Talmud.FortiethDayCounterreading
open Catalog
set_option autoImplicit false

def possible (p : Person) (s i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬s ∨ i)

theorem ordinary (s i : Prop) (h : possible «rabbi-yehudah-b-ilai» s i) (k : ¬i) : ¬s ∧ ¬possible «rabbi-yehudah-b-ilai» True i := by
  unfold possible at *
  grind

theorem counter (s : Prop) : possible «rabbi-yehudah-b-ilai» s True ∧ possible «rabbi-yehudah-b-ilai» (¬s) True := by
  unfold possible at *
  grind

end Talmud.FortiethDayCounterreading
