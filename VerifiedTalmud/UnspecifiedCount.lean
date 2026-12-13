import VerifiedTalmud.Catalog

namespace Talmud.UnspecifiedCount
open Catalog
set_option autoImplicit false

def count (p : Person) (s : Prop) (a n : Nat) := p=«abaye» ∧ ((s ∧ n=a) ∨ (¬s ∧ n=41))

theorem ambiguity (s : Prop) (a n : Nat) (x : count «abaye» s a n) : (count «abaye» (¬s) a n ↔ a=41) := by
  unfold count at *
  grind

theorem infer (s : Prop) (a n : Nat) (x : count «abaye» s a n) (h : n≠41) : s ∧ a=n ∧ ¬count «abaye» False a n := by
  unfold count at *
  grind

end Talmud.UnspecifiedCount
