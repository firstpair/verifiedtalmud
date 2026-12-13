import VerifiedTalmud.Catalog

namespace Talmud.RawEggCount
open Catalog
set_option autoImplicit false

def eggs (p : Person) (n : Nat) (a b : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((a ↔ 1≤n) ∧ (b ↔ 2≤n))

theorem separation (n : Nat) (a b : Prop) (x : eggs «rav-nahman-b-yitzhak» n a b) : (a ∧ ¬b ↔ n=1) ∧ (b → a) := by
  unfold eggs at *
  grind

theorem increment (n : Nat) (a b c d : Prop) (x : eggs «rav-nahman-b-yitzhak» n a b) (y : eggs «rav-nahman-b-yitzhak» (n+1) c d) : c ∧ (d ↔ a) := by
  unfold eggs at *
  grind

end Talmud.RawEggCount
