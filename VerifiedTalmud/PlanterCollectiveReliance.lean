import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 109a:13-14. Rav Yosef fears that five successors may leave work to one another unlike the single planter.
MODEL: Model the risk as a count of people deferring to someone else, impossible with one worker. Require at least one active successor for coverage and leave the rejected removal ruling out.
-/
namespace Talmud.PlanterCollectiveReliance
open Catalog

def test (v : Person) (n d : Nat) := v=«rav-yosef-b-chiyya» ∧ (d≤n ∧ (0<d → 1<n))

theorem criterion (d : Nat) (q : test «rav-yosef-b-chiyya» 1 d) :
    1-d=1 ∧ ¬test «rav-yosef-b-chiyya» 1 (d+1) := by
  simp [test] at * <;> omega

theorem boundary (d : Nat) (q : test «rav-yosef-b-chiyya» 5 d) :
    (0<5-d ↔ d≤4) ∧ test «rav-yosef-b-chiyya» 5 5 := by
  simp [test] at * <;> omega

end Talmud.PlanterCollectiveReliance
