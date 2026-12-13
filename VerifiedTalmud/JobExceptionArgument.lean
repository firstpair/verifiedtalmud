import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:6. Rabbi Yose son of Rabbi Yehuda rejects Job’s survival as ordinary evidence.
MODEL: Model the accompanying kidney argument conditionally. If survival with that injury requires a miracle, the same survival cannot be an ordinary counterexample from the gallbladder. No biological claim is made.
-/
namespace Talmud.JobExceptionArgument
open Catalog

def test (v w : Person) (s k m : Prop) := v=«rabbi-yose-b-yehudah» ∧ w=«job-of-uz» ∧ ((s ∧ k → m))

theorem criterion (s k m : Prop) (h : test «rabbi-yose-b-yehudah» «job-of-uz» s k m) (q : s ∧ ¬m) :
    ¬k ∧ ¬test «rabbi-yose-b-yehudah» «job-of-uz» s True m := by
  simp [test,«rabbi-yose-b-yehudah»,«job-of-uz»] at * <;> grind

theorem boundary (k m : Prop) :
    test «rabbi-yose-b-yehudah» «job-of-uz» True k m ∧ ¬test «rabbi-yose-b-yehudah» «job-of-uz» True k False ↔ k ∧ m := by
  simp [test,«rabbi-yose-b-yehudah»,«job-of-uz»] at * <;> grind

end Talmud.JobExceptionArgument
