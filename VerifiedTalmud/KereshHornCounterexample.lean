import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 59b:8. Rav Yehuda identifies the permitted one-horned keresh with the gazelle of Bei Ilaei.
MODEL: Test candidate necessary lower bounds on horn count for permission against this example only. The example does not prove sufficiency of any bound.
-/
namespace Talmud.KereshHornCounterexample
open Catalog

def test (v : Person) (n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ ((1≥n))

theorem criterion (n m : Nat) (q : test «rav-yehudah-b-yechezkel» n) (h : m>0) :
    test «rav-yehudah-b-yechezkel» (n+m) ↔ n=0 ∧ m=1 := by
  simp [test] at * <;> grind

theorem boundary (n m : Nat) :
    test «rav-yehudah-b-yechezkel» n ∧ test «rav-yehudah-b-yechezkel» m ∧ ¬test «rav-yehudah-b-yechezkel» (n+m) ↔ n=1 ∧ m=1 := by
  simp [test] at * <;> grind

end Talmud.KereshHornCounterexample
