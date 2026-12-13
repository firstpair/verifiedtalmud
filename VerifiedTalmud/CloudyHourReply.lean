import VerifiedTalmud.Catalog

namespace Talmud.CloudyHourReply
open Catalog
set_option autoImplicit false

def wood (p : Person) (b t : Prop) := p=«rava» ∧ (b ∧ ¬t)

theorem objection (b t : Prop) (h : t) : ¬wood «rava» b t ∧ ¬wood «rava» True t := by
  unfold wood at *
  grind

theorem replace (b t : Prop) (x : wood «rava» b t) : b ∧ ¬t ∧ ¬wood «rava» b (¬t) := by
  unfold wood at *
  grind

end Talmud.CloudyHourReply
