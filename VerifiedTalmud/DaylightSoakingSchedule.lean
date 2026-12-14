import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:5:1-2. The schools distinguish completion by daylight from allowing soaking to continue.
MODEL: Model unattended soaking begun before the deadline. Require completion by it on the stricter reading.
-/
namespace Talmud.DaylightSoakingSchedule
open Catalog

def test (s : Prop) (b t d : Nat) := b<d ∧ (s → b+t≤d)

theorem criterion (b t d : Nat) :
    test False b t d ∧ ¬test True b t d ↔ b<d ∧ d-b<t := by
  simp [test] at * <;> grind

theorem boundary (b t d k : Nat) (h : test True b t d) (p : 0<t) :
    test True (b+k) t d ↔ k≤d-(b+t) := by
  simp [test] at * <;> grind

end Talmud.DaylightSoakingSchedule
