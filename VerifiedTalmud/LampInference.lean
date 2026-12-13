import VerifiedTalmud.Catalog

namespace Talmud.LampInference
open Catalog
set_option autoImplicit false

def evidence (p : Person) (d n : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (d ∧ n)

theorem gap (d n : Prop) : (d ∧ ¬ evidence «rabbi-yehudah-b-ilai» d n) ↔ d ∧ ¬n := by
  unfold evidence at *
  grind

theorem independent (d : Prop) : (evidence «rabbi-yehudah-b-ilai» d True ∧ ¬ evidence «rabbi-yehudah-b-ilai» d False) ↔ d := by
  unfold evidence at *
  grind

end Talmud.LampInference
