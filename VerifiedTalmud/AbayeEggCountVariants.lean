import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 53a:9. Shmuel is credited with eight cups. Abaye is credited with eight eggs or on another account four.
MODEL: Compare counts in these two performances only, retaining both versions of Abaye’s number.
-/
namespace Talmud.AbayeEggCountVariants
open Catalog

def test (v : Person) (count : Nat) := v=«shmuel-(amora)» ∧ count=8 ∨ v=«abaye» ∧ (count=8 ∨ count=4)

theorem criterion (s a : Nat) (_h : test «shmuel-(amora)» s) (_k : test «abaye» a) :
    s=a ∨ s=2*a := by
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

theorem boundary (s a : Nat) (_h : test «shmuel-(amora)» s) (_k : test «abaye» a) :
    s+a<16 ↔ s-a=4 := by
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

end Talmud.AbayeEggCountVariants
