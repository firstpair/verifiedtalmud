import VerifiedTalmud.Catalog

namespace Talmud.PrivateKnowledge
open Catalog
set_option autoImplicit false

def witness (p : Person) (w k i : Prop) := p=«rav» ∧ ((w → k) ∧ (k → ¬i))

theorem privateCase (w k i : Prop) (x : witness «rav» w k i) (a : i) : ¬w ∧ ¬k := by
  unfold witness at *
  grind

theorem limits (w k i : Prop) (x : witness «rav» w k i) : (w → ¬i) ∧ witness «rav» False False (¬i) := by
  unfold witness at *
  grind

end Talmud.PrivateKnowledge
