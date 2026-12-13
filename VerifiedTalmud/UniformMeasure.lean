import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 83b:20-22. Rabbi Dostai rejects using monetary restitution only for unequal sizes by appealing to a uniform law.
MODEL: Compare consistency of a size-dependent remedy selector alone. The subsequent challenge changes the comparison to function.
-/
namespace Talmud.UniformMeasure
open Catalog

def test (v : Person) (x y : Nat) (monetary : Prop) := v=«rabbi-dostai-b-yehuda» ∧ (monetary ↔ x≠y)

theorem counter (a b : Nat) (m : Prop) (h : test «rabbi-dostai-b-yehuda» a a m) (k : a≠b) :
    ¬test «rabbi-dostai-b-yehuda» a b m := by
  simp [test] at * <;> grind

theorem classes (a b c d : Nat) (m : Prop) (h : test «rabbi-dostai-b-yehuda» a b m) :
    test «rabbi-dostai-b-yehuda» c d m ↔ (a=b ↔ c=d) := by
  simp [test] at * <;> grind

end Talmud.UniformMeasure
