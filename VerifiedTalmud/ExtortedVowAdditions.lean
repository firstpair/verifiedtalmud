import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 28a:9. The houses differ over extending the extorted vow from a wife to the children.
MODEL: Track numbers of dependents bound among one compelled wife and n added children. A strict reading binds just the additions. The other releases both.
-/
namespace Talmud.ExtortedVowAdditions
open Catalog

def test (strict : Prop) (n b : Nat) := (strict → b=n) ∧ (¬strict → b=0)

theorem criterion (n x y : Nat) (h : test True n x) (k : test False n y) :
    x+y=n ∧ x<n+1 ∧ y<n+1 := by
  simp [test] at * <;> grind

theorem boundary (n b : Nat) (h : test True n b) :
    test False n b ↔ n=0 := by
  simp [test] at * <;> grind

end Talmud.ExtortedVowAdditions
