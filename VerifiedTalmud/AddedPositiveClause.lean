import VerifiedTalmud.Catalog

namespace Talmud.AddedPositiveClause
open Catalog
set_option autoImplicit false

def repair (p : Person) (f n s a : Prop) := p=«rava» ∧ ((f → n) ∧ (s → a) ∧ ¬(n ∧ a))

theorem separate (f n s a : Prop) (x : repair «rava» f n s a) : ¬(f ∧ s) ∧ (s → ¬n) := by
  unfold repair at *
  grind

theorem identify (f n s a : Prop) (x : repair «rava» f n s a) (h : f ∨ s) : (s ↔ a) ∧ (f ↔ n) := by
  unfold repair at *
  grind

end Talmud.AddedPositiveClause
