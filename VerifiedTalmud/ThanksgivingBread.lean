import VerifiedTalmud.Catalog

namespace Talmud.ThanksgivingBread
open Catalog
set_option autoImplicit false

def pledge (p : Person) (b f : Prop) := p=«rav-huna» ∧ b ∧ f

theorem larger (b f : Prop) : b ∧ ¬pledge «rav-huna» b f ↔ b ∧ ¬f := by
  unfold pledge at *
  grind

theorem scope (b f : Prop) : (pledge «rav-huna» b f ↔ b) ↔ (b → f) := by
  unfold pledge at *
  grind

end Talmud.ThanksgivingBread
