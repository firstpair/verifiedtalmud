import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 151b:11. Rabbi Shimon ben Elazar urges acting while opportunity, means and control still coincide.
MODEL: Suppose each condition persists up to its own exclusive deadline. Compare the last possible starts for an uninterrupted project.
-/
namespace Talmud.OpportunityDeadline
open Catalog

def test (v : Person) (chance means control start duration : Nat) := v=«rabbi-shimon-b-elazar» ∧ start+duration≤chance ∧ start+duration≤means ∧ start+duration≤control

theorem criterion (c m s t d : Nat) :
    test «rabbi-shimon-b-elazar» c m s t d ↔ t+d≤min c (min m s) := by
  simp [test] at * <;> grind

theorem boundary (c m t d u : Nat) (h : test «rabbi-shimon-b-elazar» c m t u d) :
    ¬test «rabbi-shimon-b-elazar» c m t (u+1) d ↔ u+d=min c (min m t) := by
  simp [test] at * <;> grind

end Talmud.OpportunityDeadline
