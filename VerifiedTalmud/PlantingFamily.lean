import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 73b:3-4. Rabbi Ammi’s report groups several operations under sowing. The passage also gives independent harvesting counts.
MODEL: Count distinct categories in one lapse. Assume only planting-family and harvesting labels.
-/
namespace Talmud.PlantingFamily
open Catalog

def test (v : Person) (growth harvest : Nat) := (if v=«rabbi-ammi» ∧ 0<growth then 1 else 0)+(if 0<harvest then 1 else 0)

theorem dual (a b : Nat) :
    test «rabbi-ammi» a b=2 ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> grind

theorem marginal (a b n : Nat) :
    test «rabbi-ammi» a b<test «rabbi-ammi» (a+n) b ↔ a=0 ∧ 0<n := by
  simp [test] at * <;> grind

end Talmud.PlantingFamily
