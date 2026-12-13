import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 4:1:3. Rabbi Yirmeyah connects the new and local grain requirement for the omer with Rabbi Yishmael’s exclusion of Syria.
MODEL: Test provenance and vintage independently and count Syria as outside for the stated position.
-/
namespace Talmud.NewLocalGrain
open Catalog

def test (v : Person) (l n s : Prop) := (v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-yirmeyah») ∧ l ∧ n ∧ ¬s

theorem criterion (l s : Prop) :
    test «rabbi-yishmael-b-elisha» l True s ∧ ¬test «rabbi-yirmeyah» l False s ↔ l ∧ ¬s := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (l n : Prop) :
    test «rabbi-yirmeyah» l n False ∧ ¬test «rabbi-yishmael-b-elisha» l n True ↔ l ∧ n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.NewLocalGrain
