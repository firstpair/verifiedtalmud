import VerifiedTalmud.CourtFinality

/-!
SOURCE: Shevuot 32a:13-14. Abaye answers Rav Pappa’s proposed court-only oath requirement by invoking the repeated liability text.
MODEL: Assume repeated identical oaths and denial in court. The court-only hypothesis cannot use an outside oath and an inside series yields at most one.
-/
namespace Talmud.OathLocationInference
open Catalog

def test (v : Person) (outside : Bool) (n : Nat) := if outside then (if v=«abaye» then n else 0) else min n 1

theorem identify (o : Bool) (n : Nat) :
    1<test «abaye» o n ↔ o=true ∧ 1<n := by
  simp [test] at * <;> grind

theorem objection (o : Bool) (n : Nat) :
    test «rav-pappa» o n≤1 ∧ (test «abaye» o n=test «rav-pappa» o n ↔ o=false ∨ n=0) := by
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

theorem compareCounts (o : Bool) (n : Nat) :
    test «abaye» o n = CourtFinality.test «shimon-bar-yochai» o n := by
  cases o <;> simp [test, CourtFinality.test, Nat.min_comm]

end Talmud.OathLocationInference
