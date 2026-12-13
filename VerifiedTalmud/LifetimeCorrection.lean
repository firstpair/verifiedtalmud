import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 83b:18-20. The Gemara corrects Rava’s formulation by treating the husband’s lifetime like a third party’s, unlike the wife’s own lifetime.
MODEL: Model the possibility of an earlier endpoint by a witness timeline. No actual order of deaths is presumed.
-/
namespace Talmud.LifetimeCorrection
open Catalog

def test (v : Person) (endTime lifespan : Nat) := v=«rava» ∧ endTime<lifespan

theorem window (a b n : Nat) :
    (test «rava» a n ∧ ¬test «rava» b n) ↔ a<n ∧ n≤b := by
  simp [test] at * <;> omega

theorem possibility (a b : Nat) :
    ∃ n, test «rava» a n ∧ test «rava» b n ∧ ¬test «rava» n n := by
  exact ⟨a+b+1,by simp [test]; omega⟩

end Talmud.LifetimeCorrection
