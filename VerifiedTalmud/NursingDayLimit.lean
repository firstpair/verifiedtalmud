import VerifiedTalmud.Catalog

namespace Talmud.NursingDayLimit
open Catalog
set_option autoImplicit false

def served (p : Person) (m l : Nat) := p=«rav-ashi» ∧ (0<m ∧ m≤l)

theorem divide (m : Nat) : (served «rav-ashi» m 24 ∧ ¬served «rav-ashi» m 18) ↔ 18<m ∧ m≤24 := by
  unfold served at *
  grind

theorem latest (m : Nat) (x : served «rav-ashi» m 18) : served «rav-ashi» (m+6) 24 ∧ ¬served «rav-ashi» (m+6) 18 ↔ m>12 := by
  unfold served at *
  grind

end Talmud.NursingDayLimit
