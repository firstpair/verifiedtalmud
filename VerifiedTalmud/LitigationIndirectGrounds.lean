import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 113a:21. The baraita contrasts Yishmael and Akiva on resort to an indirect ground when neither legal system supports the requested outcome.
MODEL: Test the last resort only. Both direct opportunities are assumed available when their respective grounds hold.
-/
namespace Talmud.LitigationIndirectGrounds
open Catalog

def test (v : Person) (first second indirect : Prop) := first ∨ second ∨ v=«rabbi-yishmael-b-elisha» ∧ indirect ∨ v=«rabbi-akiva» ∧ False

theorem criterion (f s i : Prop) :
    test «rabbi-yishmael-b-elisha» f s i ∧ ¬test «rabbi-akiva» f s i ↔ ¬f ∧ ¬s ∧ i := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (f s : Prop) :
    (∀ i : Prop, test «rabbi-yishmael-b-elisha» f s i ↔ test «rabbi-akiva» f s i) ↔ f ∨ s := by
  constructor
  · intro h
    simpa [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] using (h True).mp (by simp [test])
  · intro h i
    simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.LitigationIndirectGrounds
