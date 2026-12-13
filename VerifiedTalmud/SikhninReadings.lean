import VerifiedTalmud.Catalog

namespace Talmud.SikhninReadings
open Catalog
set_option autoImplicit false

def warning (p : Person) (o d j s : Prop) := p=«rebbi-joshua-from-sikhnin» ∧ ((o ∧ d ∧ j → ¬s))

theorem lapse (o d j s : Prop) (h : warning «rebbi-joshua-from-sikhnin» o d j s) (x : s) (y : o) : (d → ¬j) ∧ (j → ¬d) := by
  unfold warning at *
  grind

theorem limit (o d j : Prop) : (warning «rebbi-joshua-from-sikhnin» o d j True ∧ warning «rebbi-joshua-from-sikhnin» o d j False) ↔ ¬(o ∧ d ∧ j) := by
  unfold warning at *
  grind

end Talmud.SikhninReadings
