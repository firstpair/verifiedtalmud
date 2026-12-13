import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 3b:14. Rabbi Yohanan excludes substitution from the list of cases without an act because its speech effects an act.
MODEL: Compare two criteria for the no-act class. The stricter one includes a legally effective verbal change among acts. Limit to cases otherwise eligible for the list.
-/
namespace Talmud.SpeechEffectClassification
open Catalog

def test (v : Person) (r p e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬p ∧ (r → ¬e))

theorem criterion (p e : Prop) :
    test «rabbi-yochanan-b-napacha» False p e ∧ ¬test «rabbi-yochanan-b-napacha» True p e ↔ ¬p ∧ e := by
  simp [test] at * <;> grind

theorem boundary (r p : Prop) :
    test «rabbi-yochanan-b-napacha» r p False ∧ ¬test «rabbi-yochanan-b-napacha» r p True ↔ r ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.SpeechEffectClassification
