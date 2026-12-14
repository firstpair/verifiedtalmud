import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 6a:2. Rabbi Meir’s mission is followed by Rabbi Shimon ben Elazar’s warning report and a resulting decree.
MODEL: Order dispatch, warning, report and decree by narrative steps. Distinguish sequence from elapsed historical time.
-/
namespace Talmud.SamaritanWineReport
open Catalog

def test (v w : Person) (d u r t : Nat) := v=«rabbi-meir» ∧ w=«rabbi-shimon-b-elazar» ∧ (d<u ∧ u<r ∧ r<t)

theorem criterion (d u r t : Nat) (q : test «rabbi-meir» «rabbi-shimon-b-elazar» d u r t) :
    d+3≤t ∧ (d+3=t ↔ u=d+1 ∧ r=d+2 ∧ t=r+1) := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (d u r t x : Nat) (q : test «rabbi-meir» «rabbi-shimon-b-elazar» d u r t) :
    test «rabbi-meir» «rabbi-shimon-b-elazar» d (u+x) (r+x) t ↔ x<t-r := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.SamaritanWineReport
