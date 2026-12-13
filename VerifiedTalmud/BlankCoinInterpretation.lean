import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 47b:4-5. Rabbi Yohanan compares the blank with Rabbi Yishmael’s portability criterion, contrasted with Rabbi Akiva’s image requirement.
MODEL: Hold other qualifications fixed and restrict to candidates in the coin discussion, excluding the agreed bath token exception.
-/
namespace Talmud.BlankCoinInterpretation
open Catalog

def test (v : Person) (b t i : Prop) := ¬t ∧ (v=«rabbi-yishmael-b-elisha» ∧ b ∨ v=«rabbi-akiva» ∧ i)

theorem criterion (b t i : Prop) :
    test «rabbi-yishmael-b-elisha» b t i ∧ ¬test «rabbi-akiva» b t i ↔ b ∧ ¬i ∧ ¬t := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (b t : Prop) :
    (test «rabbi-yishmael-b-elisha» b t True ↔ test «rabbi-akiva» b t True) ↔ (¬t → b) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.BlankCoinInterpretation
