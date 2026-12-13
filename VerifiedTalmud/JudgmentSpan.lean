import VerifiedTalmud.Catalog

namespace Talmud.JudgmentSpan
open Catalog
set_option autoImplicit false

def year (p : Person) (b e n : Nat) := p=«rav-nahman-b-yitzhak» ∧ (b<e ∧ b≤n ∧ n≤e)

theorem closed (b e i j m : Nat) (x : year «rav-nahman-b-yitzhak» b e i) (y : year «rav-nahman-b-yitzhak» b e j) (z : i≤m ∧ m≤j) : year «rav-nahman-b-yitzhak» b e m := by
  unfold year at *
  grind

theorem nextYear (b e f n : Nat) (x : year «rav-nahman-b-yitzhak» b e n) : ¬year «rav-nahman-b-yitzhak» (e+1) f n := by
  unfold year at *
  grind

end Talmud.JudgmentSpan
