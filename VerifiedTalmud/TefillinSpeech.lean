import VerifiedTalmud.Catalog

namespace Talmud.TefillinSpeech
open Catalog
set_option autoImplicit false

def count (p : Person) (s : Prop) (n : Nat) := (p=«abaye» ∨ p=«rava») ∧ ((s ∧ n=2) ∨ (¬s ∧ n=1))

theorem recover (s : Prop) (n : Nat) (h : count «abaye» s n) : count «rava» s n ∧ (n>1 ↔ s) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold count at *
  grind

theorem compare (s t : Prop) (n m : Nat) (h : count «abaye» s n) (j : count «rava» t m) : m>n ↔ ¬s ∧ t := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold count at *
  grind

end Talmud.TefillinSpeech
