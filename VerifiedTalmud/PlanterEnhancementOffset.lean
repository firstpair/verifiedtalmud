import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 109a:15-16. Rava distinguishes reimbursement of loss from forfeiture of all enhancement.
MODEL: Model net payment to the planter after offset, flooring at zero and leaving any further claim for excess damage outside the model.
-/
namespace Talmud.PlanterEnhancementOffset
open Catalog

def test (v : Person) (g l p : Nat) := v=«rava» ∧ (p=g-l)

theorem criterion (g l p : Nat) (h : test «rava» g l p) :
    p+min g l=g ∧ (p=0 ↔ g≤l) := by
  simp [test] at * <;> grind

theorem boundary (g l p k : Nat) (h : test «rava» g l p) :
    test «rava» (g+k) (l+k) p ∧ (test «rava» g (l+k) 0 ↔ p≤k) := by
  simp [test] at * <;> grind

end Talmud.PlanterEnhancementOffset
