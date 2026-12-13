import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 118b:15. Caleb reports ages forty and eighty-five and the account allocates seven years to conquest and seven to division.
MODEL: Let d be time between the mission and entry, c the conquest and s the division. The second age marks the end of conquest. Test the fourteen-year total before imposing equal durations.
-/
namespace Talmud.CalebAgePartition
open Catalog

def test (v : Person) (d c s : Nat) := v=«caleb» ∧ (40+d+c=85 ∧ c+s=14)

theorem criterion (d c s : Nat) (h : test «caleb» d c s) :
    d=31+s ∧ (c=s ↔ d=38) := by
  simp [test] at * <;> grind

theorem boundary (d c s x y : Nat) (h : test «caleb» d c s) (q : test «caleb» d x y) :
    c=x ∧ s=y := by
  simp [test] at * <;> grind

end Talmud.CalebAgePartition
