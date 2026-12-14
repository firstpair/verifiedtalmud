import VerifiedTalmud.Catalog

namespace Talmud.PreferredHalitzaOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (r s : Nat) (i v : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((i ↔ r<s) ∧ (v ↔ r<s ∨ s<r))

theorem reversal (r s : Nat) (i v : Prop) (h : order «rav-yehudah-b-yechezkel» r s i v) : (v ∧ ¬i ↔ s<r) := by
  unfold order at *
  grind

theorem exchange (r s : Nat) (i v a b : Prop) (h : order «rav-yehudah-b-yechezkel» r s i v) (k : order «rav-yehudah-b-yechezkel» s r a b) (l : r≠s) : (i ↔ ¬a) ∧ v ∧ b := by
  unfold order at *
  grind

end Talmud.PreferredHalitzaOrder
