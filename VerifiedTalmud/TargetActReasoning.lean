import VerifiedTalmud.Catalog

namespace Talmud.TargetActReasoning
open Catalog
set_option autoImplicit false

def examples (p : Person) (r s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r ∧ ¬s)

theorem contrast (r s : Prop) (x : examples «rabbi-yochanan-b-napacha» r s) : ¬(r → s) ∧ ¬(r ↔ s) := by
  unfold examples at *
  grind

theorem transfer (r s : Prop) (x : examples «rabbi-yochanan-b-napacha» r s) (q : Prop) (v : q ↔ r) : ¬(q ↔ s) := by
  unfold examples at *
  grind

end Talmud.TargetActReasoning
