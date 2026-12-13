import VerifiedTalmud.Catalog

namespace Talmud.VesselHeat
open Catalog
set_option autoImplicit false

def rationale (p : Person) (f h : Prop) := p=«rabbi-yonah» ∧ (f ∧ h)

theorem transfer (h : Prop) : (rationale «rabbi-yonah» True h ∧ ¬ rationale «rabbi-yonah» False h) ↔ h := by
  unfold rationale at *
  grind

theorem counterexample (f h : Prop) (x : h) (y : ¬ rationale «rabbi-yonah» f h) : ¬f ∧ rationale «rabbi-yonah» True h ∧ ¬(h → rationale «rabbi-yonah» f h) := by
  unfold rationale at *
  grind

end Talmud.VesselHeat
