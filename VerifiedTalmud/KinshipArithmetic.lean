import VerifiedTalmud.Catalog
/-! 28a:20–22. OBJECTION Compare Hiyya’s total with the alternative relationship count. -/
namespace Talmud.KinshipArithmetic
open Catalog

def proposal (teacher : Person) (added total : Nat) :=
  teacher = «rabbi-chiyya» ∧ total = 8 * (1+added)

theorem counts (n : Nat) :
    (proposal «rabbi-chiyya» n 24 ↔ n = 2) ∧ (proposal «rabbi-chiyya» n 32 ↔ n = 3) := by
  simp [proposal]; omega

theorem increase (a b n : Nat) (h : proposal «rabbi-chiyya» n a) (k : proposal «rabbi-chiyya» (n+1) b) :
    b = a+8 := by unfold proposal at *; omega

end Talmud.KinshipArithmetic
