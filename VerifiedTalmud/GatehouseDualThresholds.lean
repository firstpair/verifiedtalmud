import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 33b:12. Rav Yehuda’s two mezuzot are explained by Rav’s courtyard and houses arrangement.
MODEL: Track installed counts at the two distinct thresholds in the explained arrangement. Require coverage of each, not merely a total.
-/
namespace Talmud.GatehouseDualThresholds
open Catalog

def test (v w : Person) (c h : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (0<c ∧ 0<h)

theorem criterion (c h : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» c h) :
    2≤c+h ∧ (c+h=2 ↔ c=h ∧ c=1) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (c h d : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» c h) :
    test «rav-yehudah-b-yechezkel» «rav» (c-d) (h+d) ↔ d<c := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.GatehouseDualThresholds
