import VerifiedTalmud.Catalog

namespace Talmud.OwnFirstborn
open Catalog
set_option autoImplicit false

def excluded (p : Person) (v s x : Prop) := p=«rabbi-meir» ∧ (v ∧ s ∨ ¬v ∧ s ∧ x)

theorem other (s x : Prop) : (excluded «rabbi-meir» True s x ∧ ¬ excluded «rabbi-meir» False s x) ↔ s ∧ ¬x := by
  unfold excluded at *
  grind

theorem agree (s x : Prop) : (excluded «rabbi-meir» True s x ↔ excluded «rabbi-meir» False s x) ↔ (s → x) := by
  unfold excluded at *
  grind

end Talmud.OwnFirstborn
