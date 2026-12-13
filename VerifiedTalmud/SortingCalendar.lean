import VerifiedTalmud.Catalog

namespace Talmud.SortingCalendar
open Catalog
set_option autoImplicit false

def calendar (p : Person) (f s : Prop) := p=«rabbi-yonah» ∧ (f ∧ ¬s)

theorem transfer (f s : Prop) (h : calendar «rabbi-yonah» f s) : ¬(f → s) ∧ ¬(¬s → ¬f) := by
  unfold calendar at *
  grind

theorem specific (f s : Prop) (h : calendar «rabbi-yonah» f s) (x : Prop) (k : x → s) : ¬x ∧ ¬(f → x) := by
  unfold calendar at *
  grind

end Talmud.SortingCalendar
