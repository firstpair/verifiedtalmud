import VerifiedTalmud.Catalog

namespace Talmud.Appeasement
open Catalog
set_option autoImplicit false

def atonement (p : Person) (i r a : Prop) := p=«rabbi-elazar-b-azaryah» ∧ ((¬i → a) ∧ (i ∧ a → r))

theorem unfinished (i r : Prop) (x : i) (y : ¬r) : atonement «rabbi-elazar-b-azaryah» i r False ∧ ¬atonement «rabbi-elazar-b-azaryah» i r True := by
  unfold atonement at *
  grind

theorem limit (i r : Prop) : (atonement «rabbi-elazar-b-azaryah» i r True ∧ atonement «rabbi-elazar-b-azaryah» i r False) ↔ i ∧ r := by
  unfold atonement at *
  grind

end Talmud.Appeasement
