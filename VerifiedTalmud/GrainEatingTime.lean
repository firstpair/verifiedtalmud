import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 42b:2. Rav Ḥisda qualifies the child’s olive-bulk by the eating interval. The passage specifies four cubits of separation.
MODEL: Use abstract time units and integer cubits. Model the conditional distance test alone.
-/
namespace Talmud.GrainEatingTime
open Catalog

def test (v : Person) (elapsed limit distance : Nat) := v=«rav-chisda» ∧ (elapsed≤limit → 4≤distance)

theorem uncertain (a b l d : Nat) :
    test «rav-chisda» (min a b) l d ↔ test «rav-chisda» a l d ∧ test «rav-chisda» b l d := by
  simp [test] at * <;> omega

theorem transition (t l d k : Nat) :
    (¬test «rav-chisda» t l d ∧ test «rav-chisda» (t+k) l d) ↔ d<4 ∧ t≤l ∧ l<t+k := by
  simp [test] at * <;> omega

end Talmud.GrainEatingTime
