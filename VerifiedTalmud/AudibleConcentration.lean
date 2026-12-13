import VerifiedTalmud.Catalog

namespace Talmud.AudibleConcentration
open Catalog
set_option autoImplicit false

def allowed (p : Person) (q c : Prop) := p=«rav-huna» ∧ ¬q ∧ ¬c

theorem privateCase (q c : Prop) : ¬allowed «rav-huna» q c ↔ q ∨ c := by
  unfold allowed at *
  grind

theorem move (q c : Prop) (x : ¬allowed «rav-huna» q c) : allowed «rav-huna» q False ↔ c ∧ ¬q := by
  unfold allowed at *
  grind

end Talmud.AudibleConcentration
