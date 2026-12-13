import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 54a:8-9. The baraita reports one, three and five available days for initial equal blocks of lengths four through six.
MODEL: Count the days after the seventh through the end of the first clean block. Restrict to the three stated lengths. Do not extrapolate the subsequent status.
-/
namespace Talmud.InitialCleanBlock
open Catalog

def test (k d : Nat) := 4≤k ∧ k≤6 ∧ 7<d ∧ d≤2*k

theorem criterion (k d n : Nat) (q : test k d) :
    test k (d+n) ↔ n≤2*k-d := by
  simp [test] at * <;> grind

theorem boundary (k d : Nat) (h : 4≤k) (p : k≤6) :
    test k d ↔ 8≤d ∧ d-8<1+2*(k-4) := by
  simp [test] at * <;> grind

end Talmud.InitialCleanBlock
