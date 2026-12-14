import VerifiedTalmud.Catalog

namespace Talmud.ValuedRedemptionGoods
open Catalog
set_option autoImplicit false

def equivalent (p : Person) (c v a b : Prop) := p=«rebbi-yudan-the-father-of-rebbi-mattaniah1» ∧ ((a ↔ c) ∧ (b ↔ c ∨ v))

theorem extension (c v a b : Prop) (h : equivalent «rebbi-yudan-the-father-of-rebbi-mattaniah1» c v a b) : (a → b) ∧ (a≠b ↔ ¬c ∧ v) := by
  unfold equivalent at *
  grind

theorem rejection (c v a b : Prop) (h : equivalent «rebbi-yudan-the-father-of-rebbi-mattaniah1» c v a b) (k : ¬b) : ¬v ∧ ¬a ∧ ¬c := by
  unfold equivalent at *
  grind

end Talmud.ValuedRedemptionGoods
