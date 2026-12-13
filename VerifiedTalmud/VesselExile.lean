import VerifiedTalmud.Catalog

namespace Talmud.VesselExile
open Catalog
set_option autoImplicit false

def reading (p : Person) (v t l : Prop) := p=«rav-zera» ∧ ((v → ¬t) ∧ (l → t))

theorem vessels (v t l : Prop) (x : reading «rav-zera» v t l) (y : v) : ¬t ∧ ¬l := by
  unfold reading at *
  grind

theorem limits (v t : Prop) : (reading «rav-zera» v t True ∧ reading «rav-zera» v t False) ↔ ¬v ∧ t := by
  unfold reading at *
  grind

end Talmud.VesselExile
