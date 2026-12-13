import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 3:3:5. Resh Lakish attributes the collapsed-fence rule to Rabbi Meir’s liability for inaction, tested against the wall deadline.
MODEL: Apply the cited thirty days to an unremedied hazard. Count completed days from service, with liability beginning once all thirty days have elapsed.
-/
namespace Talmud.WallDeadlineAttribution
open Catalog

def test (v w : Person) (s t : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-meir» ∧ (s+30≤t)

theorem criterion (s t x : Nat) (q : s≤t) (k : ¬test «rabbi-shimon-b-lakish» «rabbi-meir» s t) :
    test «rabbi-shimon-b-lakish» «rabbi-meir» s (t+x) ↔ 0<x ∧ 30-(t-s)≤x := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-meir»] at * <;> grind

theorem boundary (s t u : Nat) (q : test «rabbi-shimon-b-lakish» «rabbi-meir» s t) (k : ¬test «rabbi-shimon-b-lakish» «rabbi-meir» u t) :
    s<u ∧ t-u<30 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-meir»] at * <;> grind

end Talmud.WallDeadlineAttribution
