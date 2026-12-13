import VerifiedTalmud.Catalog

namespace Talmud.AppointedTime
open Catalog
set_option autoImplicit false

def route (p : Person) (m x : Prop) := p=«rava» ∧ m ∧ x

theorem transfer (m x : Prop) (h : route «rava» m x) : x ∧ ¬route «rava» (¬m) x ∧ ¬route «rava» m (¬x) := by
  unfold route at *
  grind

theorem fail (m x : Prop) (h : x) : ¬route «rava» m x ↔ ¬m := by
  unfold route at *
  grind

end Talmud.AppointedTime
