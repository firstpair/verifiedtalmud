import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:2:21. Rabbi Yose son of Rabbi Yehuda’s early signs are qualified by a persistence condition reported from Rabbi Yose ben Hanina.
MODEL: Take the stated age band and two signs as fixed. Index times from observation to ordinary assessment. Require both signs to remain through that assessment, recording last observed instants under continuous presence.
-/
namespace Talmud.PersistentSignsCondition
open Catalog

def test (v w : Person) (a b t : Nat) := v=«rabbi-yose-b-yehudah» ∧ w=«rabbi-yose-b-chanina» ∧ (a≥t ∧ b≥t)

theorem criterion (a b t : Nat) :
    test «rabbi-yose-b-yehudah» «rabbi-yose-b-chanina» a b t ↔ t≤min a b := by
  simp [test,«rabbi-yose-b-yehudah»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (a b t d : Nat) (h : test «rabbi-yose-b-yehudah» «rabbi-yose-b-chanina» a b t) :
    test «rabbi-yose-b-yehudah» «rabbi-yose-b-chanina» a b (t+d) ↔ d≤a-t ∧ d≤b-t := by
  simp [test,«rabbi-yose-b-yehudah»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.PersistentSignsCondition
