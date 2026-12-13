import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 125b:14-16. Rabbi Yose counters presumptive outward passage by possible subdivision or disposal in place.
MODEL: Test only subdivision into two parts, in integer units with each piece strictly below the impurity threshold. No other route is assumed.
-/
namespace Talmud.ChestExit
open Catalog

def test (v : Person) (threshold a b : Nat) := v=«rabbi-yose-b-chalafta» ∧ a<threshold ∧ b<threshold

theorem possible (n t : Nat) :
    (∃ a b, a+b=n ∧ test «rabbi-yose-b-chalafta» t a b) ↔ n+2≤2*t := by
  constructor
  · rintro ⟨a,b,h,k⟩; unfold test at k; omega
  · intro h; exact ⟨n/2,n-n/2,by omega,by simp [test]; omega⟩

theorem edge (a b t : Nat) (h : test «rabbi-yose-b-chalafta» t a b) (p : a+b+2=2*t) :
    a=b ∧ a+1=t := by
  simp [test] at * <;> omega

end Talmud.ChestExit
