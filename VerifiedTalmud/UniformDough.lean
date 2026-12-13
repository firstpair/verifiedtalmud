import VerifiedTalmud.Catalog

namespace Talmud.UniformDough
open Catalog
set_option autoImplicit false

def warm (p : Person) (k m o : Prop) := p=«rabbi-shimon-b-lakish» ∧ (k ∧ m ∧ ¬o)

theorem exception (k m o : Prop) (x : warm «rabbi-shimon-b-lakish» k m o) : ¬(k ∧ m → o) ∧ ¬(m ↔ o) := by
  unfold warm at *
  grind

theorem uniform (k m o : Prop) (x : warm «rabbi-shimon-b-lakish» k m o) (r : Prop) (h : r ↔ o) : ¬r ∧ ¬(k → r) ∧ ¬(r ↔ m) := by
  unfold warm at *
  grind

end Talmud.UniformDough
