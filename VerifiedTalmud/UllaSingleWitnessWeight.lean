import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 47b:5. Ulla treats an accepted lone witness as two against a subsequent single contradiction.
MODEL: Compare ordinary and enhanced weight for the first testimony against a natural count of opposing units. Model only strict precedence, making no ruling on a tie.
-/
namespace Talmud.UllaSingleWitnessWeight
open Catalog

def test (v : Person) (r : Prop) (n : Nat) := v=«ulla» ∧ ((r ∧ n<2 ∨ ¬r ∧ n<1))

theorem criterion (n : Nat) :
    test «ulla» True n ∧ ¬test «ulla» False n ↔ n=1 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    (test «ulla» True (n+1) ↔ test «ulla» False n) ∧ ¬test «ulla» True (n+2) := by
  simp [test] at * <;> grind

end Talmud.UllaSingleWitnessWeight
