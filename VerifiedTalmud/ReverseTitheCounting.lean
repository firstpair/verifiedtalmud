import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 60a:15-16. Rava answers the objection about calling the tenth animal one by citing a Persian count of tens.
MODEL: Number the animals from one through ten. Reverse the spoken count and test agreement with position if the reverse number denotes tens, without generalizing the linguistic claim.
-/
namespace Talmud.ReverseTitheCounting
open Catalog

def test (v : Person) (p n : Nat) := v=«rava» ∧ (0<p ∧ p≤10 ∧ p+n=11)

theorem criterion (p n : Nat) (h : test «rava» p n) :
    10*n=p ↔ p=10 := by
  simp [test] at * <;> grind

theorem boundary (p n : Nat) (h : test «rava» p n) :
    n≠p ∧ 10*n-p=11*(10-p) := by
  simp [test] at * <;> grind

end Talmud.ReverseTitheCounting
