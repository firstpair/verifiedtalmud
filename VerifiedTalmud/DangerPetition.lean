import VerifiedTalmud.Catalog

namespace Talmud.DangerPetition
open Catalog
set_option autoImplicit false

def occasion (p : Person) (v a t : Prop) := p=«rav-chisda» ∧ ((v ∧ a) ∨ (¬v ∧ t))

theorem both (a t : Prop) : (occasion «rav-chisda» True a t ∧ occasion «rav-chisda» False a t) ↔ a ∧ t := by
  unfold occasion at *
  grind

theorem separate (a t : Prop) : (¬(occasion «rav-chisda» True a t ↔ occasion «rav-chisda» False a t)) ↔ (a ↔ ¬t) := by
  unfold occasion at *
  grind

end Talmud.DangerPetition
