import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 18b:5-6. Rabbi Yose and Rabbi Meir differ on a replacement held by the priest, but doubtful tithe need not share that dispute.
MODEL: Compare gift liabilities for a docket containing only the disputed replacements and the exempt doubtful tithe cases. Use the clarification in the response rather than the rejected extension.
-/
namespace Talmud.ReplacementAndTithe
open Catalog

def test (v : Person) (r t n : Nat) := n≤r+t ∧ (v=«rabbi-yose-b-chalafta» ∧ n=0 ∨ v=«rabbi-meir» ∧ n=r)

theorem criterion (r t n m : Nat) (h : test «rabbi-yose-b-chalafta» r t n) (q : test «rabbi-meir» r t m) :
    m-n=r ∧ r+t-m=t := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»] at * <;> grind

theorem boundary (r t n k : Nat) (h : test «rabbi-meir» r t n) (q : k≤r) :
    test «rabbi-meir» (r-k) (t+k) (n-k) ∧ (n-k=0 ↔ k=r) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»] at * <;> grind

end Talmud.ReplacementAndTithe
