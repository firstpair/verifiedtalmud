import VerifiedTalmud.Catalog

namespace Talmud.SharedVision
open Catalog
set_option autoImplicit false

def vision (p : Person) (e i d : Prop) := p=«rava» ∧ ((e → i) ∧ (d → i))

theorem detail (e i d : Prop) (x : vision «rava» e i d) (h : e) : i ∧ vision «rava» e i False := by
  unfold vision at *
  grind

theorem asymmetry (i d : Prop) : (vision «rava» True i d ∧ vision «rava» False i d) ↔ i := by
  unfold vision at *
  grind

end Talmud.SharedVision
