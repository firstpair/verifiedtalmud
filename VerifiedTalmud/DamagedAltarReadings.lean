import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 61a:1-2. The first reconciliation assigns one baraita to Rabbi Yishmael and one to the Sages. A second reconciles by timing.
MODEL: Following the English expansion of the terse attribution, test Rabbi Yishmael’s intact-altar condition for the firstborn, holding other requirements fixed. Do not combine the alternative reconciliation.
-/
namespace Talmud.DamagedAltarReadings
open Catalog

def test (v : Person) (damage repair meal : Nat) := v=«rabbi-yishmael-b-elisha» ∧ damage≤repair ∧ (meal<damage ∨ repair≤meal)

theorem criterion (d r m : Nat) (h : d≤r) :
    ¬test «rabbi-yishmael-b-elisha» d r m ↔ d≤m ∧ m<r := by
  simp [test] at * <;> grind

theorem boundary (d r m k : Nat) (h : d≤m) (j : m<r) :
    test «rabbi-yishmael-b-elisha» d r (m+k) ↔ r-m≤k := by
  simp [test] at * <;> grind

end Talmud.DamagedAltarReadings
