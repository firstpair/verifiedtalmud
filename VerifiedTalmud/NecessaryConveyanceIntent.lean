import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 15b:2-3. Rabbi Eliezer distinguishes necessary from unnecessary conveyance for invalidating intent.
MODEL: Isolate this ground of invalidation for two possible acts, assessing necessity separately at each act.
-/
namespace Talmud.NecessaryConveyanceIntent
open Catalog

def test (v : Person) (a n b m : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((a ∧ n ∨ b ∧ m))

theorem criterion (a n b m : Prop) :
    test «rabbi-eliezer-b-hyrcanus» a n b m ∧ ¬test «rabbi-eliezer-b-hyrcanus» a n False m ↔ b ∧ m ∧ (¬a ∨ ¬n) := by
  simp [test] at * <;> grind

theorem boundary (a n b m : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» a n b m ∧ test «rabbi-eliezer-b-hyrcanus» a n b True ↔ b ∧ ¬m ∧ (¬a ∨ ¬n) := by
  simp [test] at * <;> grind

end Talmud.NecessaryConveyanceIntent
