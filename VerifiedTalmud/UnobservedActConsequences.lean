import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 86a:6-9. Supervision affects covering and the restriction concerning parent and offspring, but Rabbi Meir and the sages differ without supervision.
MODEL: Assume effective supervision where present. Record covering, subsequent prohibition and the sages’ view as a flag. The latter prohibit even when there is no penalty. Keep any decision on consumption separate.
-/
namespace Talmud.UnobservedActConsequences
open Catalog

def test (v : Person) (s c p g : Prop) := v=«rabbi-meir» ∧ ((c ↔ s) ∧ (p ↔ s ∨ g))

theorem criterion (s c p g : Prop) (h : test «rabbi-meir» s c p g) :
    (c → p) ∧ ((p ∧ ¬c) ↔ g ∧ ¬s) := by
  simp [test] at * <;> grind

theorem boundary (s c p : Prop) :
    (test «rabbi-meir» s c p True ∧ test «rabbi-meir» s c p False) ↔ s ∧ c ∧ p := by
  simp [test] at * <;> grind

end Talmud.UnobservedActConsequences
