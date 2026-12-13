import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:6:2. The objection to Rabbi Yohanan ben Gudgada’s testimony distinguishes legal capacity from expressed consent.
MODEL: Compare the questioned requirement of consent absent capacity with a reading allowing both situations. Leave extensions of the testimony unsettled.
-/
namespace Talmud.GudgadaConsentObjection
open Catalog

def test (v : Person) (r c s : Prop) := v=«rabbi-yohanan-b-gudgada» ∧ (r → c ∨ s)

theorem criterion (c s : Prop) :
    test «rabbi-yohanan-b-gudgada» False c s ∧ ¬test «rabbi-yohanan-b-gudgada» True c s ↔ ¬c ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    test «rabbi-yohanan-b-gudgada» r True s ∧ ¬test «rabbi-yohanan-b-gudgada» r False s ↔ r ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.GudgadaConsentObjection
