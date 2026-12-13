import VerifiedTalmud.Catalog

namespace Talmud.AnimalTitheGift
open Catalog
set_option autoImplicit false

def analogy (p : Person) (g s a : Prop) := p=«rabbi-meir» ∧ (g ∧ ¬s ∧ ¬a)

theorem sale (g s a : Prop) (x : analogy «rabbi-meir» g s a) : ¬(g → s) ∧ ¬(g → a) := by
  unfold analogy at *
  grind

theorem disjunctive (g s a : Prop) (x : analogy «rabbi-meir» g s a) : ¬(g → (s ∨ a)) := by
  unfold analogy at *
  grind

end Talmud.AnimalTitheGift
