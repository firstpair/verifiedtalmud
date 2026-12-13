import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:3:7. Rabbi Shimon ben Yoḥai reconciles a fixed rain decree with a change of benefit by distribution.
MODEL: Partition the fixed amount into useful and diverted quantities in common units, omitting dew and wind as separate influences.
-/
namespace Talmud.RainDistributionLedger
open Catalog

def test (v : Person) (t u d : Nat) := v=«shimon-bar-yochai» ∧ (u+d=t)

theorem criterion (t u d x y : Nat) (h : test «shimon-bar-yochai» t u d) (k : test «shimon-bar-yochai» t x y) :
    x-u=d-y ∧ (x>u ↔ y<d) := by
  simp [test] at * <;> grind

theorem boundary (t u d k : Nat) (h : test «shimon-bar-yochai» t u d) :
    (∃ y, test «shimon-bar-yochai» t (u+k) y) ↔ k≤d := by
  constructor
  · rintro ⟨y,q⟩
    simp [test] at * <;> omega
  · intro q
    exact ⟨d-k,by simp [test] at * <;> omega⟩

end Talmud.RainDistributionLedger
