import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 43b:10-11. The leaven baraita challenges denying Rabbi Eliezer’s use of the compound inclusive phrase.
MODEL: Separate a blanket rejection from local nonapplication. Model the leaven mixture and the questioned extension as two possible uses, leaving the stated difficulty unresolved.
-/
namespace Talmud.CompoundInclusionDifficulty
open Catalog

def test (v : Person) (b l u : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((b → ¬l ∧ ¬u))

theorem criterion (b u : Prop) (q : test «rabbi-eliezer-b-hyrcanus» b True u) :
    ¬b ∧ test «rabbi-eliezer-b-hyrcanus» b True (¬u) := by
  simp [test] at * <;> grind

theorem boundary (l u : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True l u ∧ ¬(l ↔ u) ↔ False := by
  simp [test] at * <;> grind

end Talmud.CompoundInclusionDifficulty
