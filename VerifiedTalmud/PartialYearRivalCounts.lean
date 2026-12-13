import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 44b:14-15. Rabbi Yohanan’s thirty-day explanation of Rabbi Meir’s year count faces a one-day counterexample.
MODEL: Isolate only the proposed arithmetic of crediting a partial year. Compare elapsed days one and thirty with no decision on the final interpretation.
-/
namespace Talmud.PartialYearRivalCounts
open Catalog

def test (v w : Person) (b : Prop) (d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-meir» ∧ ((b ∧ 30≤d ∨ ¬b ∧ 1≤d))

theorem criterion (d : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-meir» False d ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-meir» True d ↔ 0<d ∧ d≤29 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

theorem boundary (d k : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-meir» False d) (h : ¬test «rabbi-yochanan-b-napacha» «rabbi-meir» True d) :
    test «rabbi-yochanan-b-napacha» «rabbi-meir» True (d+k) ↔ 0<k ∧ 30-d≤k ∧ 30-d≤29 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

end Talmud.PartialYearRivalCounts
