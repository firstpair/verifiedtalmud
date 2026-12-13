import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 108b:11. The ark’s three levels are assigned to refuse, animals and people in ascending order.
MODEL: Number the three floors one through three and require the three occupied heights in increasing order. No physical claims about the ark are assumed.
-/
namespace Talmud.ArkStoreyAssignment
open Catalog

def test (r a p : Nat) := 0<r ∧ r<a ∧ a<p ∧ p≤3

theorem criterion (r a p : Nat) (h : test r a p) :
    r=1 ∧ a=2 ∧ p=3 := by
  simp [test] at * <;> omega

theorem boundary (r a p k : Nat) (h : test r a p) :
    ¬(r<k ∧ k<a) ∧ ¬(a<k ∧ k<p) ∧ r+p=2*a := by
  simp [test] at * <;> omega

end Talmud.ArkStoreyAssignment
