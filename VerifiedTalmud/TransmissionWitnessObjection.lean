import VerifiedTalmud.Catalog

namespace Talmud.TransmissionWitnessObjection
open Catalog
set_option autoImplicit false

def challenge (p : Person) (s f r : Prop) := p=«rav-zera» ∧ (s ∧ (s → ¬f) ∧ (r → f))

theorem challengeFails (s f r : Prop) (h : challenge «rav-zera» s f r) : ¬f ∧ ¬r := by
  unfold challenge at *
  grind

theorem limit : ¬(∀ s f r : Prop, s → (r → f) → challenge «rav-zera» s f r) := by
 intro h
 have t := h True True True trivial (by simp)
 simp [challenge] at t

end Talmud.TransmissionWitnessObjection
