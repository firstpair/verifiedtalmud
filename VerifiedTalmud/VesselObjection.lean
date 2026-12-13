import VerifiedTalmud.Catalog

namespace Talmud.VesselObjection
open Catalog
set_option autoImplicit false

def incident (p : Person) (v r : Prop) := p=«rav-ashi» ∧ (¬v ∧ r)

theorem counterexample (v r : Prop) (h : incident «rav-ashi» v r) : ¬(r → v) ∧ ¬(¬v → ¬r) := by
  unfold incident at *
  grind

theorem scopeTest (v r : Prop) (h : incident «rav-ashi» v r) (x : Prop) (k : r → v ∨ x) : x ∧ ¬(x → v) := by
  unfold incident at *
  grind

end Talmud.VesselObjection
