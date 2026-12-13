import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 110b:7-8. Rav Nahman bar Yitzhak reads the disagreement as whether the water has a fixed measure.
MODEL: Follow the explanation comparing precisely three log with a larger consecration. Assume three are poured from that amount in the festival case. The flag selects a fixed initial quantity without resolving the parenthetical attribution.
-/
namespace Talmud.WaterMeasureExcess
open Catalog

def test (v : Person) (e : Prop) (n : Nat) := v=«rav-nahman-b-yitzhak» ∧ (3≤n ∧ (e → n=3))

theorem criterion (n : Nat) :
    test «rav-nahman-b-yitzhak» False n ∧ ¬test «rav-nahman-b-yitzhak» True n ↔ 3<n := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (q : test «rav-nahman-b-yitzhak» False n) (r : k≤n) :
    test «rav-nahman-b-yitzhak» True (n-k) ↔ k=n-3 := by
  simp [test] at * <;> omega

end Talmud.WaterMeasureExcess
