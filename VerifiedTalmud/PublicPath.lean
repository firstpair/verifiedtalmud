import VerifiedTalmud.Catalog

namespace Talmud.PublicPath
open Catalog
set_option autoImplicit false

def follow (p : Person) (s t : Prop) := p=«rav-zera» ∧ (s ↔ t)

theorem honor (s t : Prop) (x : follow «rav-zera» s t) : ((s ∧ t) ↔ t) ∧ ¬(s ↔ ¬t) := by
  unfold follow at *
  grind

theorem change (s t u v : Prop) (x : follow «rav-zera» s t) (y : follow «rav-zera» u v) : (¬(s ↔ u) ↔ ¬(t ↔ v)) := by
  unfold follow at *
  grind

end Talmud.PublicPath
