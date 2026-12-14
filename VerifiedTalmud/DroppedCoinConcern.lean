import VerifiedTalmud.Catalog

namespace Talmud.DroppedCoinConcern
open Catalog
set_option autoImplicit false

def risk (p : Person) (d r a : Prop) := p=«rava» ∧ ((d ↔ r) ∧ (a ↔ ¬r))

theorem classify (d r a : Prop) (x : risk «rava» d r a) : (a ↔ ¬d) ∧ ¬(a ∧ d) := by
  unfold risk at *
  grind

theorem explanation (d r a : Prop) (x : risk «rava» d r a) (v : Prop) (y : risk «rava» (¬d) r v) : False := by
  unfold risk at *
  grind

end Talmud.DroppedCoinConcern
