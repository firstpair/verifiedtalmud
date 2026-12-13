import VerifiedTalmud.Catalog

namespace Talmud.AttributionSilence
open Catalog
set_option autoImplicit false

def recognized (speaker pupil teacher : Person) (explicitlyKnown inferred : Prop) :=
  speaker = «rabbi-yaakov-b-idi» ∧
  ((pupil = «joshua» ∧ teacher = «moses») ∨
   (pupil = «rabbi-elazar-b-pedat» ∧ teacher = «rabbi-yochanan-b-napacha»)) ∧
  (explicitlyKnown ∨ inferred)

theorem analogy (a b : Prop) :
    (recognized «rabbi-yaakov-b-idi» «joshua» «moses» False a ↔
     recognized «rabbi-yaakov-b-idi» «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» False b) ↔ (a ↔ b) := by
  simp [recognized]

theorem counterexample :
    ∃ inferred : Prop, recognized «rabbi-yaakov-b-idi» «joshua» «moses» False True ∧
      ¬recognized «rabbi-yaakov-b-idi» «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» False inferred := by
  exact ⟨False,by simp [recognized]⟩

end Talmud.AttributionSilence
