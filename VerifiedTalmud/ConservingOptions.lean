import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 12a:1-3. Rav Yosef explains the preferred choice for ḥalitza as preserving possibilities for others.
MODEL: Track loss of priestly marriage eligibility alone in a pair where either woman can receive release. Count one loss when an eligible woman is chosen.
-/
namespace Talmud.ConservingOptions
open Catalog

def test (v : Person) (first second chooseFirst : Prop) := v=«rav-yosef-b-chiyya» ∧ ((chooseFirst ∧ first) ∨ (¬chooseFirst ∧ second))

theorem criterion (f s : Prop) :
    test «rav-yosef-b-chiyya» f s True ∧ ¬test «rav-yosef-b-chiyya» f s False ↔ f ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    (∀ c : Prop, test «rav-yosef-b-chiyya» f s c) ↔ f ∧ s := by
  constructor
  · intro h
    exact ⟨by simpa [test] using h True,by simpa [test] using h False⟩
  · intro h c
    simp [test] at * <;> grind

end Talmud.ConservingOptions
