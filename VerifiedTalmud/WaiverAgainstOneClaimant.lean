import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 93a:4-9. Shmuel’s first waiver case preserves the middle claimant’s dispute against the third.
MODEL: Take the stated fifty and the equality of the other awards in the two-hundred case. Contrast a hypothetical reading excluding the middle claimant from the entire first hundred. In the latter model assume equal sharing of the second hundred only.
-/
namespace Talmud.WaiverAgainstOneClaimant
open Catalog

def test (v : Person) (a b c : Nat) := v=«shmuel-(amora)» ∧ (a=50 ∧ b=c ∧ a+b+c=200)

theorem criterion (a b c : Nat) (h : test «shmuel-(amora)» a b c) :
    b=75 ∧ b-a=25 := by
  simp [test] at * <;> grind

theorem boundary (a b c x : Nat) (h : test «shmuel-(amora)» a b c) (q : 2*x=100) :
    2*b>100 ∧ b-x=c-x ∧ b+c-2*x=50 := by
  simp [test] at * <;> grind

end Talmud.WaiverAgainstOneClaimant
