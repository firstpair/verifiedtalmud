import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:4:8. Rabbi Yose son of Rabbi Abun describes pouring and mixing once more in another vessel.
MODEL: Let a and b be positive initial quantities and assume lossless transfer into two successive receiving vessels. Count required capacities without reading full as filled to the brim.
-/
namespace Talmud.MixingThirdVessel
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (0<a ∧ 0<b ∧ a+b≤x ∧ a+b≤y)

theorem criterion (a b x y : Nat) (h : test «rebbi-yose-b-rebbu-abun» a b x y) :
    a<min x y ∧ b<min x y := by
  simp [test] at * <;> grind

theorem boundary (a b x y k : Nat) (h : test «rebbi-yose-b-rebbu-abun» a b x y) :
    test «rebbi-yose-b-rebbu-abun» (a+k) b x y ↔ k≤min x y-(a+b) := by
  simp [test] at * <;> grind

end Talmud.MixingThirdVessel
