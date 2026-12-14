import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 106b:21. The baraita gives Doeg thirty-four years and Ahithophel thirty-three in support of falling short of half a lifespan.
MODEL: Compare a common integral reference lifespan using strict doubling without rounding.
-/
namespace Talmud.PairedLifespanBound
open Catalog

def test (v : Person) (n : Nat) := v=«doeg» ∧ 2*34<n ∨ v=«achitofel» ∧ 2*33<n

theorem criterion (n : Nat) :
    test «achitofel» n ∧ ¬test «doeg» n ↔ n=67 ∨ n=68 := by
  simp [test,«doeg»,«achitofel»] at * <;> grind

theorem boundary (n : Nat) :
    test «doeg» n ∧ test «achitofel» n ↔ 69≤n := by
  simp [test,«doeg»,«achitofel»] at * <;> grind

end Talmud.PairedLifespanBound
