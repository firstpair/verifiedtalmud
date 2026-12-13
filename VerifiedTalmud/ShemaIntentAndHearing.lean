import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 15a:22. Rabbi Elazar ben Azarya’s reported requirement of audibility is met with Rabbi Meir’s emphasis on intent.
MODEL: Test the express considerations separately, not retrospective validity.
-/
namespace Talmud.ShemaIntentAndHearing
open Catalog

def test (v : Person) (r a i : Prop) := r ∧ (v=«rabbi-elazar-b-azaryah» ∧ a ∨ v=«rabbi-meir» ∧ i)

theorem criterion (r a i : Prop) :
    test «rabbi-meir» r a i ∧ ¬test «rabbi-elazar-b-azaryah» r a i ↔ r ∧ i ∧ ¬a := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-meir»] at * <;> grind

theorem boundary (r a i : Prop) :
    ¬(test «rabbi-elazar-b-azaryah» r a i ∧ test «rabbi-meir» r a i) ∧ test «rabbi-elazar-b-azaryah» r True i ∧ test «rabbi-meir» r True i ↔ r ∧ i ∧ ¬a := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-meir»] at * <;> grind

end Talmud.ShemaIntentAndHearing
