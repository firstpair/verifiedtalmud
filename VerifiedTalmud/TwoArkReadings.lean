import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:1:5. Rabbi Yehuda ben Lakish’s two arks are defended by two location puzzles which the Sages answer separately.
MODEL: Let each literal spatial reading create a need for a second ark. Model the frontlet and shelter answers as independent removals of those inferences. Do not treat removal as proof of one ark.
-/
namespace Talmud.TwoArkReadings
open Catalog

def test (v : Person) (f s : Prop) := v=«rebbi-jehudah-b-laqish» ∧ (¬f ∨ ¬s)

theorem criterion (f s : Prop) :
    ¬test «rebbi-jehudah-b-laqish» f s ↔ f ∧ s := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) (_h : test «rebbi-jehudah-b-laqish» f s) :
    test «rebbi-jehudah-b-laqish» True s ∧ test «rebbi-jehudah-b-laqish» f True ↔ ¬f ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.TwoArkReadings
