import VerifiedTalmud.Catalog

namespace Talmud.SuspendedNun
open Catalog
set_option autoImplicit false

def attribution (p : Person) (z m n : Prop) := p=«yehonatan-ben-gershom» ∧ ((z ↔ m) ∧ (¬z ↔ n))

theorem exclusive (z m n : Prop) (x : attribution «yehonatan-ben-gershom» z m n) : (m ∨ n) ∧ ¬(m ∧ n) := by
  unfold attribution at *
  grind

theorem change (z m n : Prop) (x : attribution «yehonatan-ben-gershom» z m n) : attribution «yehonatan-ben-gershom» (¬z) n m ∧ ¬attribution «yehonatan-ben-gershom» (¬z) m n := by
  unfold attribution at *
  grind

end Talmud.SuspendedNun
