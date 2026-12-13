import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 56b:12-14. Rava suggests the exclusion concerns manufacture without worship. Rav Pappa offers gestures, qualified by the discussion as outside customary worship.
MODEL: Model candidate explanations of the exclusion, without deriving practical liability. Test what follows if at least one of these explanations works.
-/
namespace Talmud.AlternativeExclusion
open Catalog

def test (v : Person) (making gesture customary : Prop) := v=«rava» ∧ making ∨ v=«rav-pappa» ∧ gesture ∧ ¬customary

theorem criterion (m g c : Prop) :
    (test «rava» m g c ∨ test «rav-pappa» m g c) ∧ ¬test «rava» m g c ↔ ¬m ∧ g ∧ ¬c := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (g c : Prop) :
    (∀ m : Prop, test «rava» m g c ∨ test «rav-pappa» m g c → m) ↔ ¬g ∨ c := by
  constructor
  · intro h
    have k := h False
    simp [test,«rava»,«rav-pappa»] at k <;> grind
  · intro h m k
    simp [test,«rava»,«rav-pappa»] at k <;> grind

end Talmud.AlternativeExclusion
