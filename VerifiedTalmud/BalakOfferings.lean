import VerifiedTalmud.Catalog

namespace Talmud.BalakOfferings
open Catalog
set_option autoImplicit false

def offerings (p : Person) (b s : Nat) := p=«rav» ∧ b=42 ∧ s=1000

theorem ratio (b s : Nat) (x : offerings «rav» b s) : 23 * b<s ∧ s<24 * b := by
  unfold offerings at *
  grind

theorem remainder (b s : Nat) (h : offerings «rav» b s) : s-23 * b=34 ∧ 24 * b-s=8 := by
  unfold offerings at *
  grind

end Talmud.BalakOfferings
