import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 80b:1-4. Rabbi Eliezer’s hive ruling contrasts with the Rabbis on prosbol, impurity and Sabbath liability.
MODEL: Limit to the hive in place. Select his land analogy by l and compare the two packages without asserting a general law of movables.
-/
namespace Talmud.HiveStatusBundle
open Catalog

def test (v : Person) (l p i h : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((p ↔ l) ∧ (i ↔ ¬l) ∧ (h ↔ l))

theorem criterion (p i h : Prop) :
    (∃ l : Prop, test «rabbi-eliezer-b-hyrcanus» l p i h) ↔ (p ↔ ¬i) ∧ (p ↔ h) := by
  constructor
  · rintro ⟨x,q⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨p,?_⟩
    simp [test] at * <;> grind

theorem boundary (l p i h : Prop) (q : test «rabbi-eliezer-b-hyrcanus» l p i h) :
    test «rabbi-eliezer-b-hyrcanus» (¬l) (¬p) (¬i) (¬h) ∧ ¬test «rabbi-eliezer-b-hyrcanus» (¬l) p i (¬h) := by
  simp [test] at * <;> grind

end Talmud.HiveStatusBundle
