import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 23b:5. Rabbi Meir reserves two, ten and nine log for later separation.
MODEL: Assume the hundred-log barrel of the English explanation and disjoint allocations. Test physical sufficiency only.
-/
namespace Talmud.BarrelCapacityReserve
open Catalog

def test (v : Person) (used : Nat) := v=«rabbi-meir» ∧ used+2+10+9≤100

theorem bound (u x : Nat) (h : test «rabbi-meir» u) :
    test «rabbi-meir» (u+x) ↔ x≤79-u := by
  simp [test] at * <;> omega

theorem joint (a b : Nat) (h : test «rabbi-meir» a) (k : test «rabbi-meir» b) :
    ¬test «rabbi-meir» (a+b) ↔ 79-a<b ∧ 79-b<a := by
  simp [test] at * <;> omega

end Talmud.BarrelCapacityReserve
