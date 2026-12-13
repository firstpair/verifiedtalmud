import VerifiedTalmud.Catalog

namespace Talmud.PilgrimTrust
open Catalog
set_option autoImplicit false

/- In Jerusalem, sancta and heave are the two categories here. -/
def trusted (p : Person) (sancta pilgrimage : Prop) :=
  p = «rav-zera» ∧ (sancta ∨ pilgrimage)

theorem relevant (s : Prop) :
    ¬(trusted «rav-zera» s True ↔ trusted «rav-zera» s False) ↔ ¬s := by
  simp [trusted]

theorem necessary (s t : Prop) :
    (trusted «rav-zera» s t ∧ ¬s) ↔ (¬s ∧ t) := by
  unfold trusted
  grind

theorem cannot_generalize :
    ¬∃ byCity : Prop → Prop, ∀ s t, trusted «rav-zera» s t ↔ byCity True := by
  rintro ⟨f,h⟩
  have a := h False True
  have b := h False False
  simp [trusted] at a b
  contradiction

end Talmud.PilgrimTrust
