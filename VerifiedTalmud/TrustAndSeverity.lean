import VerifiedTalmud.Catalog

namespace Talmud.TrustAndSeverity
open Catalog
set_option autoImplicit false

def inference (p : Person) (s l : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (s → l)

theorem conflict (s l : Prop) (j : inference «rabbi-yehudah-b-ilai» s l) (r : s → ¬l) : ¬s := by
  unfold inference at *
  grind

theorem diagnostic (s l : Prop) (given : s) : (inference «rabbi-yehudah-b-ilai» s l ↔ ¬(s → ¬l)) ∧ (¬ inference «rabbi-yehudah-b-ilai» s l ↔ ¬l) := by
  unfold inference at *
  grind

end Talmud.TrustAndSeverity
