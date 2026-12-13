import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 50b:5. Rava reconciles unto and above the heavens by distinguishing intention.
MODEL: Code the two descriptions as alternative readings for an act, with the higher phrase for its own sake.
-/
namespace Talmud.HeavenPhrases
open Catalog

def test (v : Person) (sincere above : Prop) := v=«rava» ∧ (sincere ↔ above)

theorem diagnosis (a b c d : Prop) (h : test «rava» a b) (k : test «rava» c d) :
    ¬(b ↔ d) ↔ ¬(a ↔ c) := by
  simp [test] at * <;> grind

theorem reversal (a b : Prop) (h : test «rava» a b) :
    test «rava» (¬a) (¬b) ∧ ¬test «rava» (¬a) b := by
  simp [test] at * <;> grind

end Talmud.HeavenPhrases
