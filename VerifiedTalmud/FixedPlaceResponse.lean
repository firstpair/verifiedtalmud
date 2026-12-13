import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:1:5. Rabbi Abbahu’s reported practice prompts a challenge met with fixed place and ground-contact distinctions.
MODEL: Test the counterexample under the two proposed restrictions jointly, without assigning the anonymous replies to him.
-/
namespace Talmud.FixedPlaceResponse
open Catalog

def test (v : Person) (a f g : Prop) := v=«rabbi-abahu» ∧ (a ∧ f ∧ g)

theorem criterion (a f g : Prop) (q : a) :
    ¬test «rabbi-abahu» a f g ↔ ¬f ∨ ¬g := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) :
    test «rabbi-abahu» a f True ∧ ¬test «rabbi-abahu» a f False ↔ a ∧ f := by
  simp [test] at * <;> grind

end Talmud.FixedPlaceResponse
