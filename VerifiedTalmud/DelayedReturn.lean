import VerifiedTalmud.Catalog

namespace Talmud.DelayedReturn
open Catalog
set_option autoImplicit false

def permanent (p : Person) (r : Prop) := p=«rabbi-meir» ∧ (¬r)

theorem later (l r : Prop) (h : permanent «rabbi-meir» r) (x : l) : ¬(l → r) ∧ ¬permanent «rabbi-meir» True := by
  unfold permanent at *
  grind

theorem temporary (l r : Prop) : ((r → l) ∧ ¬permanent «rabbi-meir» r) ↔ l ∧ r := by
  unfold permanent at *
  grind

end Talmud.DelayedReturn
