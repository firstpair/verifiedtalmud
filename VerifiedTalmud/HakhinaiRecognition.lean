import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:11-12. Rabbi Hananya identifies the girl by the name called at the river when he cannot find his home.
MODEL: Test the sufficiency of that clue. Suppose the matching person is his daughter or another bearer of the name. Neither uniqueness nor a rival bearer is asserted by the text.
-/
namespace Talmud.HakhinaiRecognition
open Catalog

def test (v : Person) (d o : Prop) := v=«rabbi-hananyah-b-hakhinai» ∧ (d ∨ o)

theorem criterion (o : Prop) :
    (∀ d : Prop, test «rabbi-hananyah-b-hakhinai» d o → d) ↔ ¬o := by
  constructor
  · exact fun h q => h False ⟨rfl,Or.inr q⟩
  · exact fun h _ q => q.2.resolve_right h

theorem boundary (d o : Prop) (h : test «rabbi-hananyah-b-hakhinai» d o) (q : ¬(d ∧ o)) :
    (d ↔ ¬o) ∧ (o ↔ ¬d) := by
  simp [test] at * <;> grind

end Talmud.HakhinaiRecognition
