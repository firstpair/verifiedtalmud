import VerifiedTalmud.Catalog

namespace Talmud.ChestOaths
open Catalog
set_option autoImplicit false

def oaths (p : Person) (h c t : Prop) := p=«rava» ∧ h ∧ c ∧ t

theorem residual (h c t : Prop) (a : h) : ¬oaths «rava» h c t ↔ ¬c ∨ ¬t := by
  unfold oaths at *
  grind

theorem joint (h c t : Prop) : oaths «rava» h c t ↔ oaths «rava» h True True ∧ oaths «rava» True c t := by
  unfold oaths at *
  grind

end Talmud.ChestOaths
