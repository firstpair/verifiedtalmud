import VerifiedTalmud.Catalog

namespace Talmud.BuildingSight
open Catalog
set_option autoImplicit false

def visibility (p : Person) (v z t : Prop) := p=«rava» ∧ ((z ↔ ¬v) ∧ (t → v))

theorem blocked (v z t : Prop) (x : visibility «rava» v z t) (h : z) : ¬v ∧ ¬t := by
  unfold visibility at *
  grind

theorem possible (v z : Prop) : (visibility «rava» v z True ∧ visibility «rava» v z False) ↔ v ∧ ¬z := by
  unfold visibility at *
  grind

end Talmud.BuildingSight
