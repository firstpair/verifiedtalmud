import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 71a:13. The inference about Rabbi Yose’s annulment rule meets his rejection of the affliction classification.
MODEL: Assume the indefinite case entails annulment power. Test whether the power must rest on affliction alone by allowing an unnamed alternative ground.
-/
namespace Talmud.AdornmentAnnulmentChallenge
open Catalog

def test (v : Person) (i g a : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((i → g ∨ a))

theorem criterion (i g a : Prop) (h : test «rabbi-yose-b-chalafta» i g a) (p : ¬g) :
    (i → a) ∧ (¬a → ¬i) ∧ (test «rabbi-yose-b-chalafta» i g (¬a) ↔ ¬i) := by
  simp [test] at * <;> grind

theorem boundary (i g : Prop) :
    test «rabbi-yose-b-chalafta» i g True ∧ ¬test «rabbi-yose-b-chalafta» i g False ↔ i ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.AdornmentAnnulmentChallenge
