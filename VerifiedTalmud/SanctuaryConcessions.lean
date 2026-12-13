import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryConcessions
open Catalog
set_option autoImplicit false

def counts (p : Person) (a b : Nat) := p=«rabbi-chiyya» ∧ a=2 ∧ b=2 ∨ p=«bar-kappara» ∧ a=1 ∧ b=1

theorem totals (a b c d : Nat) (x : counts «rabbi-chiyya» a b) (y : counts «bar-kappara» c d) : a+b=2*(c+d) ∧ a-c=b-d := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold counts at *
  grind

theorem consistency (q : Person) (a b : Nat) (x : counts q a b) : a=b ∧ a+b≠3 ∧ (q=«bar-kappara» ↔ b=1) := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold counts at *
  grind

end Talmud.SanctuaryConcessions
