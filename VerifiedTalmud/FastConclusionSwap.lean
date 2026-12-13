import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 17a:2-3. The reversal of fast blessings needs an implicit cry for Elijah but both terms appear for Samuel.
MODEL: Select one prayer and one cry. A true first flag assigns the cry to Elijah. The second accepts the doubled answer me as crying.
-/
namespace Talmud.FastConclusionSwap
open Catalog

def test (v w : Person) (e c : Prop) := v=«samuel-(prophet)» ∧ w=«elijah» ∧ ((e → c))

theorem criterion (c : Prop) :
    (test «samuel-(prophet)» «elijah» False c ∧ test «samuel-(prophet)» «elijah» True c) ↔ c := by
  simp [test,«samuel-(prophet)»,«elijah»] at * <;> grind

theorem boundary (e : Prop) :
    (∀ c : Prop, test «samuel-(prophet)» «elijah» e c) ↔ ¬e := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · simp [test] at * <;> grind

end Talmud.FastConclusionSwap
