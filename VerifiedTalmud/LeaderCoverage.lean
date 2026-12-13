import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 34b:13-15. Rabban Gamliel extends the prayer leader’s representation from the unskilled to the skilled.
MODEL: Compare his argument with the Rabbis’ initial answer. Assume all are present and otherwise eligible. Leave the later dispute about concession open.
-/
namespace Talmud.LeaderCoverage
open Catalog

def test (v : Person) (expert novice represented : Nat) := v=«rabban-gamliel» ∧ represented=expert+novice

theorem difference (e n r : Nat) (h : test «rabban-gamliel» e n r) :
    r-n=e ∧ (r>2*n ↔ n<e) := by
  simp [test] at * <;> omega

theorem training (e n r k : Nat) (h : test «rabban-gamliel» e n r) :
    test «rabban-gamliel» (e+k) (n-k) r ↔ k≤n := by
  simp [test] at * <;> omega

end Talmud.LeaderCoverage
