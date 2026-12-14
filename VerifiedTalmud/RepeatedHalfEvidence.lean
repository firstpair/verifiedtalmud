import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 103b:10-14. Rabbi Elazar’s stronger illustration of Rabbi Yohanan’s ruling yields two conclusions.
MODEL: In two half-quantity encounters, the second counts on a throat measure if fresh or still classified as food. A retained-quantity test never reaches a whole here.
-/
namespace Talmud.RepeatedHalfEvidence
open Catalog

def test (v w : Person) (t f s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-pedat» ∧ (t ∧ (f ∨ s))

theorem criterion (t s : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t True s ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t False s ↔ t ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (t s : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t False s) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t True s ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» False True s ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t False False := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.RepeatedHalfEvidence
