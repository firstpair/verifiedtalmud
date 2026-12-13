import VerifiedTalmud.Catalog

namespace Talmud.KettleCapacity
open Catalog
set_option autoImplicit false

def ready (p : Person) (a b : Nat) := p=«rav-yitzhak-b-rav-yehudah» ∧ (a ≤ 10 ∧ b ≤ 10 ∧ a+b ≥ 10)

theorem split (a b : Nat) (h : ready «rav-yitzhak-b-rav-yehudah» a b) : 5 ≤ a ∨ 5 ≤ b := by
  unfold ready at *
  grind

theorem lost (a b : Nat) (h : ready «rav-yitzhak-b-rav-yehudah» a b) (exactly : a+b=10) (ha : 0<a) : ¬ready «rav-yitzhak-b-rav-yehudah» (a-1) b ∧ ready «rav-yitzhak-b-rav-yehudah» (a-1) (b+1) := by
  unfold ready at *
  grind

end Talmud.KettleCapacity
