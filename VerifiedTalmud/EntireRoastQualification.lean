import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:1:7. Rabbi Yose the Galilean excludes even a partly boiled or cooked animal from the whole-roast category.
MODEL: Assume the stated arrangement and a positive quantity. Partition the total into fully roasted, boiled and otherwise cooked parts in disjoint units.
-/
namespace Talmud.EntireRoastQualification
open Catalog

def test (v : Person) (r b c : Nat) := v=«rabbi-yose-hagelili» ∧ (0<r+b+c ∧ r=r+b+c)

theorem criterion (r b c : Nat) :
    test «rabbi-yose-hagelili» r b c ↔ 0<r ∧ b=0 ∧ c=0 := by
  simp [test] at * <;> grind

theorem boundary (r b c x : Nat) (h : 0<r+b+c) (q : x≤b+c) :
    test «rabbi-yose-hagelili» (r+x) (b+c-x) 0 ↔ x=b+c := by
  simp [test] at * <;> grind

end Talmud.EntireRoastQualification
