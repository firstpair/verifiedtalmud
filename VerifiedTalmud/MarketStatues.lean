import VerifiedTalmud.Catalog

namespace Talmud.MarketStatues
open Catalog
set_option autoImplicit false

def gap (p : Person) (c w t : Nat) := p=«rabbi-shimon-b-lakish» ∧ (c≤t ∧ t<w)

theorem maker (c w t : Nat) (h : w≤c) : ¬ gap «rabbi-shimon-b-lakish» c w t ∧ (c≤t → w≤t) := by
  unfold gap at *
  grind

theorem witness (c w t : Nat) (x : gap «rabbi-shimon-b-lakish» c w t) : gap «rabbi-shimon-b-lakish» c w c ∧ gap «rabbi-shimon-b-lakish» c w (w-1) ∧ c<w := by
  unfold gap at *
  grind

end Talmud.MarketStatues
