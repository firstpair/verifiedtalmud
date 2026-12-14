import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 80a:6-7. Abaye restricts the objection to two combs while Rava attributes the baraita to a different view.
MODEL: Consider a hive with at least two combs. Model the number still within the general food presumption after Abaye’s carveout or after setting aside the whole objection as a rival teaching under Rava. No personal ruling on honey is inferred for Rava.
-/
namespace Talmud.TwoReservedCombs
open Catalog

def test (v : Person) (n x : Nat) := 2≤n ∧ (v=«abaye» ∧ x+2=n ∨ v=«rava» ∧ x=n)

theorem criterion (n x y : Nat) (h : test «abaye» n x) (k : test «rava» n y) :
    x<y ∧ (x=0 ↔ y=2) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (n x m y : Nat) (h : test «abaye» n x) (q : test «abaye» m y) :
    test «abaye» (n+m) (x+y+2) ∧ ¬test «abaye» (n+m) (x+y) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.TwoReservedCombs
