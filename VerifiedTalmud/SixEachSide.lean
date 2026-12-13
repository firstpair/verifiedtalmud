import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 45b:2. Rabba explains why both six and six and a total of twenty-four are needed.
MODEL: Pair each hand with its corresponding foot. Test the numerical sufficiency of the total, leaving the separate visibility condition aside.
-/
namespace Talmud.SixEachSide
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbah-b-nachmani» ∧ a+b+c+d=24

theorem balanced (a b c d : Nat) (h : test «rabbah-b-nachmani» a b c d) (i : a≤6) (j : b≤6) (k : c≤6) (l : d≤6) :
    a=6 ∧ b=6 ∧ c=6 ∧ d=6 := by
  simp [test] at * <;> omega

theorem counterfamily (k : Nat) (h : 0<k) (u : k≤6) :
    test «rabbah-b-nachmani» (6-k) (6+k) (6-k) (6+k) ∧ 6-k≠6+k := by
  simp [test] at * <;> omega

end Talmud.SixEachSide
