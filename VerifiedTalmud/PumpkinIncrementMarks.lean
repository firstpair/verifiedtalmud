import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:12. Rabbi requires marking the pumpkin after successive designations while Rabban Shimon ben Gamliel allows customary computation.
MODEL: Assume the same integral portions a and b and an initially unmarked pumpkin of length n. Compare the two physical marks with the computed total, without endorsing the proposed majority interpretation.
-/
namespace Talmud.PumpkinIncrementMarks
open Catalog

def test (v w : Person) (a b n x y : Nat) := v=«rabi» ∧ w=«rabban-shimon-b-gamliel-(ii)» ∧ (x=a ∧ y=x+b ∧ y≤n)

theorem criterion (a b n x y : Nat) (q : test «rabi» «rabban-shimon-b-gamliel-(ii)» a b n x y) :
    n-y=(n-a)-b ∧ y=a+b := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (a b n x y : Nat) (q : test «rabi» «rabban-shimon-b-gamliel-(ii)» a b n x y) :
    test «rabi» «rabban-shimon-b-gamliel-(ii)» b a n b y ∧ (test «rabi» «rabban-shimon-b-gamliel-(ii)» b a n x y ↔ a=b) := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.PumpkinIncrementMarks
