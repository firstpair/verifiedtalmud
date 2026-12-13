import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 140b:24-25. Abaye reconciles opposite descriptions by agreeing on the direction from donkey to ox.
MODEL: For the two species encode whether the source is called fine, whether the donkey is called fine under the convention, and whether the source is the donkey. Target is the other animal.
-/
namespace Talmud.FeedingDescriptorReversal
open Catalog

def test (v : Person) (f d s : Prop) := v=«abaye» ∧ ((f ↔ d) ∧ s)

theorem criterion (f d s : Prop) :
    test «abaye» f d s ↔ test «abaye» (¬f) (¬d) s := by
  simp [test] at * <;> grind

theorem boundary (f d s : Prop) (q : test «abaye» f d s) :
    ¬test «abaye» (¬f) d s ∧ ¬test «abaye» (¬f) (¬d) (¬s) := by
  simp [test] at * <;> grind

end Talmud.FeedingDescriptorReversal
