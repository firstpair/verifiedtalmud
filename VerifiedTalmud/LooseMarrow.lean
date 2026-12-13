import VerifiedTalmud.Catalog

namespace Talmud.LooseMarrow
open Catalog
set_option autoImplicit false

/- For the specified detached olive-bulk compare the two routes only. -/
def transmits (speaker source : Person) (human pierced : Prop) :=
  speaker = «rabbi-binyamin-b-giddel» ∧ source = «rabbi-yochanan-b-napacha» ∧
    (human ∨ pierced)

theorem type_sensitive (hole : Prop) :
    ¬(transmits «rabbi-binyamin-b-giddel» «rabbi-yochanan-b-napacha» True hole ↔
      transmits «rabbi-binyamin-b-giddel» «rabbi-yochanan-b-napacha» False hole)
      ↔ ¬hole := by simp [transmits]

theorem cannot_recover :
    ¬∃ f : Prop → Prop, ∀ h p,
      (f (transmits «rabbi-binyamin-b-giddel» «rabbi-yochanan-b-napacha» h p) ↔ p) := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [transmits] at a b
  contradiction

end Talmud.LooseMarrow
