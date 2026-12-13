import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 66a:19. Rava’s teaching combines the two earlier days with the inferred third day and calls for seven clean days.
MODEL: Use a ritual count only. Require both exclusion of the labor exemption and the inferred third occurrence to trigger this argument. At uninterrupted completion let t count days from before the first day and c count clean days after day three.
-/
namespace Talmud.ThirdDayCleanCount
open Catalog

def test (v : Person) (e o : Prop) (t c : Nat) := v=«rava» ∧ (e ∧ o ∧ t=3+c ∧ 7≤c)

theorem criterion (e o : Prop) (t c : Nat) (q : test «rava» e o t c) :
    10≤t ∧ (t=10 ↔ c=7) := by
  simp [test] at * <;> grind

theorem boundary (e o : Prop) (t c : Nat) (q : t=3+c) (k : ¬test «rava» e o t c) (h : 10≤t) :
    ¬e ∨ ¬o := by
  simp [test] at * <;> grind

end Talmud.ThirdDayCleanCount
