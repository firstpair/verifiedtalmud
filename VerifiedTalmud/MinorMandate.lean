import VerifiedTalmud.Catalog

namespace Talmud.MinorMandate
open Catalog
set_option autoImplicit false

def appointment (speaker : Person) (adolescent father self : Prop) :=
  speaker = «rav-nachman-b-yaakov» ∧
  ((self ∧ adolescent ∧ ¬father) ∨ (¬self ∧ father))

theorem exclusive (n f : Prop) :
    ¬(appointment «rav-nachman-b-yaakov» n f True ∧
      appointment «rav-nachman-b-yaakov» n f False) := by
  unfold appointment
  grind

theorem gap (n f : Prop) :
    (¬∃ s, appointment «rav-nachman-b-yaakov» n f s) ↔ ¬n ∧ ¬f := by
  constructor
  · intro h
    have a : ¬appointment «rav-nachman-b-yaakov» n f True := fun k => h ⟨_,k⟩
    have b : ¬appointment «rav-nachman-b-yaakov» n f False := fun k => h ⟨_,k⟩
    unfold appointment at a b
    grind
  · unfold appointment
    grind

end Talmud.MinorMandate
