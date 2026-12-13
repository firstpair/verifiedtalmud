import VerifiedTalmud.Catalog

namespace Talmud.CompanionWait
open Catalog
set_option autoImplicit false

/-! MODEL an early worshipper finishes at first, the other at second.
Leaving at the instant of completion counts as waiting. -/
def leavesAlone (p : Person) (first second wait : Nat) :=
  p = «abba-binyamin» ∧ first + wait < second

theorem least_wait (a b d : Nat) :
    ¬leavesAlone «abba-binyamin» a b d ↔ b-a ≤ d := by
  simp [leavesAlone]
  omega

theorem robust (a lo hi d : Nat) (h : lo ≤ hi) :
    (∀ b, lo ≤ b → b ≤ hi → ¬leavesAlone «abba-binyamin» a b d) ↔ hi-a ≤ d := by
  simp only [least_wait]
  constructor
  · intro k
    exact k hi h (Nat.le_refl _)
  · intros
    omega

theorem simultaneous_exit (a b : Nat) :
    ¬leavesAlone «abba-binyamin» a b (b-a) ∧
    ¬leavesAlone «abba-binyamin» b a (a-b) ∧ a+(b-a) = b+(a-b) := by
  rw [least_wait,least_wait]
  omega

end Talmud.CompanionWait
