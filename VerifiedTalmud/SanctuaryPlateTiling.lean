import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 57a:6. The account describes the sanctuary plated with square tablets one cubit on each side.
MODEL: For two adjoining rectangular strips of fixed common height h, assume integral dimensions, exact tiling without overlap and no openings. Count square-cubit tablets, leaving actual sanctuary dimensions open.
-/
namespace Talmud.SanctuaryPlateTiling
open Catalog

def test (h a b n : Nat) := n=h*a+h*b

theorem criterion (h a b n : Nat) (q : test h a b n) :
    n=h*(a+b) ∧ n=a*h+b*h := by
  simp [test,Nat.mul_add,Nat.mul_comm] at * <;> grind

theorem boundary (h a b n k : Nat) (q : test h a b n) :
    test h a (b+k) (n+h*k) := by
  simp [test,Nat.mul_add] at * <;> omega

end Talmud.SanctuaryPlateTiling
