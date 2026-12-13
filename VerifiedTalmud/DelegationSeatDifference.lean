import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 44b:14. Rabbi Yehuda calls for five members of the Great Court where the first ruling calls for three.
MODEL: Count original members and replacements actually drawn as distinct Jerusalem delegates. Model exact composition rather than minimum validity.
-/
namespace Talmud.DelegationSeatDifference
open Catalog

def test (v : Person) (u : Prop) (a b : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (((u ∧ a+b=5) ∨ (¬u ∧ a+b=3)))

theorem criterion (a b k : Nat) (q : test «rabbi-yehudah-b-ilai» False a b) :
    test «rabbi-yehudah-b-ilai» True a (b+k) ↔ k=2 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (q : test «rabbi-yehudah-b-ilai» True a b) :
    (test «rabbi-yehudah-b-ilai» False a (b-2) ↔ a≤3) ∧ (3≤a ∨ 3≤b) := by
  simp [test] at * <;> grind

end Talmud.DelegationSeatDifference
