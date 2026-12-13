import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 4:2:3. Rabbi Yehoshua ben Levi limits reimbursement to annona and head tax. Rav extends it to any forced payment on a neighbor’s behalf.
MODEL: Assume disjoint monetary amounts in common units. Exclude the disputed fine analogy.
-/
namespace Talmud.NeighborAssessments
open Catalog

def test (v : Person) (annona poll other : Nat) := annona+poll+(if v=«rav» then other else 0)

theorem gap (a p x : Nat) :
    test «rav» a p x-test «rabbi-yehoshua-b-levi» a p x=x ∧ (test «rabbi-yehoshua-b-levi» a p x=test «rav» a p x ↔ x=0) := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav»] at * <;> omega

theorem transfer (a p x k : Nat) (h : k≤x) :
    test «rav» (a+k) p (x-k)=test «rav» a p x ∧ test «rabbi-yehoshua-b-levi» (a+k) p (x-k)=test «rabbi-yehoshua-b-levi» a p x+k := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav»] at * <;> omega

end Talmud.NeighborAssessments
