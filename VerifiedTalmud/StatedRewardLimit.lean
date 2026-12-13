import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 110b:2-3. Rami bar Tamrei invokes the stated reward exception to court enforcement.
MODEL: Count positive precepts in a docket. Only test which survive this exception, without inferring actual compulsion.
-/
namespace Talmud.StatedRewardLimit
open Catalog

def test (v : Person) (listed rewarded left : Nat) := v=«rami-b-tamrei» ∧ left+rewarded=listed

theorem criterion (l r k : Nat) (h : test «rami-b-tamrei» l r k) :
    k=0 ↔ l=r := by
  simp [test] at * <;> grind

theorem boundary (l r k j : Nat) (h : test «rami-b-tamrei» l r k) :
    test «rami-b-tamrei» (l+j) (r+j) k ∧ ¬test «rami-b-tamrei» (l+j+1) (r+j) k := by
  simp [test] at * <;> grind

end Talmud.StatedRewardLimit
