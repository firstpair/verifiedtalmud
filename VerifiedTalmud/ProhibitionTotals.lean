import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 24a:15-16. Abaye’s cited examples carry four and five counts for the putita and ant respectively.
MODEL: Add independent transgression counts only, with no conclusion about the use of a particular verse.
-/
namespace Talmud.ProhibitionTotals
open Catalog

def test (v : Person) (fish ant : Nat) := if v=«abaye» then 4*fish+5*ant else 0

theorem reconstruct (a b : Nat) :
    test «abaye» a b-4*(a+b)=b := by
  simp [test] at * <;> omega

theorem trade (a b x y : Nat) :
    test «abaye» (a+x) b=test «abaye» a (b+y) ↔ 4*x=5*y := by
  simp [test] at * <;> omega

end Talmud.ProhibitionTotals
