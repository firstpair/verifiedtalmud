import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:2:2. Hillel and Shammai are said to have brought one earlier controversy to four.
MODEL: Keep open whether the original issue is retained. Count distinct new disputes and surviving old ones rather than later schools.
-/
namespace Talmud.EarlierDisputeCount
open Catalog

def test (v : Person) (peer : Person) (retained added : Nat) := v=«hillel» ∧ peer=«shammai» ∧ retained≤1 ∧ retained+added=4

theorem criterion (r a : Nat) (h : test «hillel» «shammai» r a) :
    3≤a ∧ a≤4 ∧ (a=3 ↔ r=1) := by
  simp [test,«hillel»,«shammai»] at * <;> grind

theorem boundary (r a x y : Nat) (h : test «hillel» «shammai» r a) (k : test «hillel» «shammai» x y) :
    (a<y ↔ x<r) ∧ y-a=r-x := by
  simp [test,«hillel»,«shammai»] at * <;> grind

end Talmud.EarlierDisputeCount
