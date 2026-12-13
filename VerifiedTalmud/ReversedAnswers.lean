import VerifiedTalmud.Catalog

namespace Talmud.ReversedAnswers
open Catalog
set_option autoImplicit false

def answers (p : Person) (n q : Nat) := (p=«rabbi-pinchas-b-yair» ∧ q=12*n) ∨ (p=«shimon-bar-yochai» ∧ q=24*n)

theorem equivalent (n m q : Nat) (x : answers «rabbi-pinchas-b-yair» n q) (y : answers «shimon-bar-yochai» m q) : n=2*m ∧ q=24*m := by
  have distinct : «rabbi-pinchas-b-yair» ≠ «shimon-bar-yochai» := by decide
  unfold answers at *
  grind

theorem same (n a b : Nat) (x : answers «rabbi-pinchas-b-yair» n a) (y : answers «shimon-bar-yochai» n b) : b=2*a ∧ (a=b ↔ n=0) := by
  have distinct : «rabbi-pinchas-b-yair» ≠ «shimon-bar-yochai» := by decide
  unfold answers at *
  grind

end Talmud.ReversedAnswers
