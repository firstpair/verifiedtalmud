import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:4:12. Rav Yehuda asks Rabbi Elazar about what the brothers and their children are wearing at partition.
MODEL: For otherwise divisible ordinary clothing, compare brothers’ clothing b against children’s clothing c. The distributable total also includes an independent baseline e. Leave special garments to the later discussion.
-/
namespace Talmud.BrothersGarmentPartition
open Catalog

def test (v w : Person) (b c e x : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rabbi-elazar-b-pedat» ∧ (x+c=e+b+c)

theorem criterion (b c e x : Nat) (q : test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» b c e x) :
    x=e+b+c ↔ c=0 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (b c e x y : Nat) (h : test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» b c e x) (q : y≤b) :
    test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» (b-y) (c+y) e (x-y) ∧ x-(x-y)=y := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> omega

end Talmud.BrothersGarmentPartition
