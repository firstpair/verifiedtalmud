import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10a:2-4. Turnus Rufus and Rabbi Akiva predict opposite responses to aid using servant and son analogies.
MODEL: Treat approval and anger as incompatible in these two parables. Each analogy has force only if its respective relationship label controls the inference. Keep the choice of analogy distinct from scriptural naming.
-/
namespace Talmud.PrisonerAnalogyChoice
open Catalog

def test (v : Person) (s b a : Prop) := (v=«turnus-rufus» ∧ (s → ¬a)) ∨ (v=«rabbi-akiva» ∧ (b → a))

theorem criterion (s b a : Prop) (q : test «turnus-rufus» s b a) (h : test «rabbi-akiva» s b a) :
    ¬(s ∧ b) := by
  simp [test,«turnus-rufus»,«rabbi-akiva»] at * <;> grind

theorem boundary (s b : Prop) :
    (test «turnus-rufus» s b True ∧ test «rabbi-akiva» s b True ↔ ¬s) ∧ (test «turnus-rufus» s b False ∧ test «rabbi-akiva» s b False ↔ ¬b) := by
  simp [test,«turnus-rufus»,«rabbi-akiva»] at * <;> grind

end Talmud.PrisonerAnalogyChoice
