import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 129a:17-18. The account attributed to Rav Nahman bar Yitzhak describes reaching a quarter-log by samples from seven shops.
MODEL: Reconstruct only the volume arithmetic in twenty-eighths of a log. A final sample may carry the sum past the threshold. No medical conclusion is drawn.
-/
namespace Talmud.SevenShopMeasure
open Catalog

def test (v : Person) (a b : Nat) := v=«rav-nahman-b-yitzhak» ∧ (a<7 ∧ 7≤a+b)

theorem criterion (a b : Nat) (h : test «rav-nahman-b-yitzhak» a b) :
    0<7-a ∧ 7-a≤b ∧ a+b-7=b-(7-a) := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : test «rav-nahman-b-yitzhak» a b) (q : k≤b) :
    test «rav-nahman-b-yitzhak» a (b-k) ↔ k≤a+b-7 := by
  simp [test] at * <;> grind

end Talmud.SevenShopMeasure
