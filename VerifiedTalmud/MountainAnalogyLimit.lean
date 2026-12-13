import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 23a:6-7. Rabbi Ami challenges Rabbi Yoḥanan’s reported formation analogy with a mountain. The response distinguishes a clod from the named referent.
MODEL: Compare wording alone with wording plus actual membership in the class named. No empirical diagnosis.
-/
namespace Talmud.MountainAnalogyLimit
open Catalog

def test (v : Person) (word member : Prop) := v=«rabbi-yochanan-b-napacha» ∧ word ∧ member ∨ v=«rabbi-ammi» ∧ word

theorem criterion (w m : Prop) :
    test «rabbi-ammi» w m ∧ ¬test «rabbi-yochanan-b-napacha» w m ↔ w ∧ ¬m := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] at * <;> grind

theorem boundary (w : Prop) :
    (∀ m : Prop, test «rabbi-yochanan-b-napacha» w m ↔ test «rabbi-ammi» w m) ↔ ¬w := by
  constructor
  · intro h
    simpa [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] using h False
  · intro h m
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»,h]

end Talmud.MountainAnalogyLimit
