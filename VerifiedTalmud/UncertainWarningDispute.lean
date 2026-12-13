import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:7:6. Rabbi Yohanan and Resh Lakish disagree about accepting an uncertain warning in the two festival days case.
MODEL: Count certain and doubtful warnings separately. Hold other conditions fixed and assume certain warnings qualify under both.
-/
namespace Talmud.UncertainWarningDispute
open Catalog

def test (v : Person) (c d n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ n=c+d ∨ v=«rabbi-shimon-b-lakish» ∧ n=c

theorem criterion (c d m n : Nat) (h : test «rabbi-yochanan-b-napacha» c d m) (q : test «rabbi-shimon-b-lakish» c d n) :
    m-n=d ∧ (m=n ↔ d=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (c d m n k : Nat) (h : test «rabbi-yochanan-b-napacha» c d m) (q : test «rabbi-shimon-b-lakish» c d n) (u : k≤d) :
    test «rabbi-yochanan-b-napacha» (c+k) (d-k) m ∧ test «rabbi-shimon-b-lakish» (c+k) (d-k) (n+k) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.UncertainWarningDispute
