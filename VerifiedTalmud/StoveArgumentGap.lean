import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 20b:8. Abba Shaul contrasts the two tables and transfers the open altar from a closed personal stove to an open one.
MODEL: Separate the starting case from a monotonic transfer premise and the independent objection to unequal tables.
-/
namespace Talmud.StoveArgumentGap
open Catalog

def test (v : Person) (a b m n : Prop) := v=«abba-shaul» ∧ ((m → a → b) ∧ (n → b))

theorem criterion (m n : Prop) :
    test «abba-shaul» True False m n ↔ ¬m ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (a b m n : Prop) (h : test «abba-shaul» a b m n) (k : ¬b) (q : m ∨ n) :
    ¬a ∧ m ∧ ¬n := by
  simp [test] at * <;> grind

end Talmud.StoveArgumentGap
