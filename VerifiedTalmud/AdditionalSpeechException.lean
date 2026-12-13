import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 3a:18. Yose the Galilean enumerates three exceptions to the action requirement. Yose ben Ḥanina adds precedence of heave over first fruits.
MODEL: Track only the action prerequisite with the original three grouped together. Other prerequisites are assumed.
-/
namespace Talmud.AdditionalSpeechException
open Catalog

def test (v : Person) (action original earlyHeave : Prop) := (v=«rabbi-yose-hagelili» ∨ v=«rabbi-yose-b-chanina») ∧ (action ∨ original ∨ v=«rabbi-yose-b-chanina» ∧ earlyHeave)

theorem criterion (a o e : Prop) :
    test «rabbi-yose-b-chanina» a o e ∧ ¬test «rabbi-yose-hagelili» a o e ↔ ¬a ∧ ¬o ∧ e := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (a o : Prop) :
    (∀ e : Prop, test «rabbi-yose-hagelili» a o e ↔ test «rabbi-yose-b-chanina» a o e) ↔ a ∨ o := by
  constructor
  · intro h
    have := h True
    simp [test,«rabbi-yose-hagelili»,«rabbi-yose-b-chanina»] at * <;> grind
  · intro h e
    simp [test,«rabbi-yose-hagelili»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.AdditionalSpeechException
