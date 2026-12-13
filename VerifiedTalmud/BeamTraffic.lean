import VerifiedTalmud.Catalog

namespace Talmud.BeamTraffic
open Catalog
set_option autoImplicit false

def traffic (p : Person) (w : Nat) (r s : Prop) := p=«rav-ashi» ∧ (r ∧ (w<4 → s))

theorem cross (w : Nat) (r s : Prop) (h : traffic «rav-ashi» w r s) (q : w<4) : ¬(s → ¬r) ∧ ¬(r → 4≤w) := by
  unfold traffic at *
  grind

theorem necessary (w : Nat) (r : Prop) : (traffic «rav-ashi» w r True ∧ ¬traffic «rav-ashi» w r False) ↔ r ∧ w<4 := by
  unfold traffic at *
  grind

end Talmud.BeamTraffic
