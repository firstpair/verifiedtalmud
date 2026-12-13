import VerifiedTalmud.Catalog

namespace Talmud.DeputyStandby
open Catalog
set_option autoImplicit false

def standby (p : Person) (d s : Prop) := p=«rabbi-hanina-segan-hakohanim» ∧ ((s ↔ d))

theorem exclusivity (d s : Prop) (x : standby «rabbi-hanina-segan-hakohanim» d s) : (¬d ↔ ¬s) ∧ ¬(s ∧ ¬d) := by
  unfold standby at *
  grind

theorem change (d s a b : Prop) (h : standby «rabbi-hanina-segan-hakohanim» d s) (k : standby «rabbi-hanina-segan-hakohanim» a b) (x : ¬s ∧ b) : ¬d ∧ a := by
  unfold standby at *
  grind

end Talmud.DeputyStandby
