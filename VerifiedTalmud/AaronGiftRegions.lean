import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:4:17. The twenty-four gifts to Aaron and his sons are grouped into Temple, Jerusalem and country allocations.
MODEL: Track how many of each class are included in a partial inventory. The classes are disjoint in this enumeration.
-/
namespace Talmud.AaronGiftRegions
open Catalog

def test (v : Person) (t j c : Nat) := v=«aaron» ∧ (t≤10 ∧ j≤4 ∧ c≤10)

theorem criterion (t j c : Nat) (q : test «aaron» t j c) :
    (t+j+c=24 ↔ t=10 ∧ j=4 ∧ c=10) ∧ t+j+c≤24 := by
  simp [test] at * <;> omega

theorem boundary (t j c : Nat) (q : test «aaron» t j c) (h : 20<t+j+c) :
    0<j ∧ 6<t ∧ 6<c ∧ t+j+c-20≤j := by
  simp [test] at * <;> omega

end Talmud.AaronGiftRegions
