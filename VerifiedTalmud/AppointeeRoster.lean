import VerifiedTalmud.Catalog

namespace Talmud.AppointeeRoster
open Catalog
set_option autoImplicit false

def praised (p : Person) (a c : Prop) := p=«rabbi-hizkiyah» ∧ (a ∨ c)

theorem nondiagnostic (a : Prop) : praised «rabbi-hizkiyah» a True ∧ praised «rabbi-hizkiyah» (¬a) True := by
  unfold praised at *
  grind

theorem scope (a c : Prop) (h : ¬praised «rabbi-hizkiyah» a c) : ¬a ∧ ¬c ∧ praised «rabbi-hizkiyah» True c := by
  unfold praised at *
  grind

end Talmud.AppointeeRoster
