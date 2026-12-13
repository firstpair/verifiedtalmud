import VerifiedTalmud.Catalog

namespace Talmud.DelayedConsent
open Catalog
set_option autoImplicit false

def period (p : Person) (n : Nat) (a s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s ↔ 12≤n ∧ ¬a))

theorem elapsed (n k : Nat) (a : Prop) (h : n<12) : (period «rabbi-yochanan-b-napacha» (n+k) a True ↔ 12-n≤k ∧ ¬a) := by
  unfold period at *
  grind

theorem loss (n k : Nat) (a b : Prop) (x : period «rabbi-yochanan-b-napacha» n a True) (y : period «rabbi-yochanan-b-napacha» (n+k) b False) : ¬a ∧ b ∧ 12≤n := by
  unfold period at *
  grind

end Talmud.DelayedConsent
