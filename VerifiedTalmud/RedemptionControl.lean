import VerifiedTalmud.Catalog

namespace Talmud.RedemptionControl
open Catalog
set_option autoImplicit false

def control (p : Person) (t : Nat) (w : Prop) := p=«rav-ashi» ∧ ¬w ∧ t≥10

theorem delay (t : Nat) (x : t<10) : ¬control «rav-ashi» t False ∧ control «rav-ashi» (t+(10-t)) False := by
  unfold control at *
  grind

theorem contrast (t : Nat) : (control «rav-ashi» t False ∧ ¬control «rav-ashi» t True) ↔ t≥10 := by
  unfold control at *
  grind

end Talmud.RedemptionControl
