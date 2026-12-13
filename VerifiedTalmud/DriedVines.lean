import VerifiedTalmud.Catalog

namespace Talmud.DriedVines
open Catalog
set_option autoImplicit false

def vine (p : Person) (b s : Prop) := p=«rabbi-meir» ∧ (b ∧ ¬s)

theorem distinction (b s : Prop) (x : vine «rabbi-meir» b s) : ¬(b → s) ∧ ¬(¬s → ¬b) := by
  unfold vine at *
  grind

theorem test (b s : Prop) (x : vine «rabbi-meir» b s) (e : Prop) : ((b ∧ ¬e → s) ↔ e) ∧ (vine «rabbi-meir» b (¬s) → False) := by
  unfold vine at *
  grind

end Talmud.DriedVines
