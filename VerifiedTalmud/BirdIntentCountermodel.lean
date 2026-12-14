import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 50b:2-3. Rava’s inference against prior intent is challenged by Rabbi Zeira’s case of a bird not previously present.
MODEL: Treat renewed intent as required unless both opportunity and legal efficacy of the prior designation are present. Compare earlier designation as ineffective with a reading permitting it in principle.
-/
namespace Talmud.BirdIntentCountermodel
open Catalog

def test (v : Person) (o : Prop) := v=«rava» ∨ v=«rav-zera» ∧ ¬o

theorem criterion (o : Prop) :
    test «rava» o ∧ ¬test «rav-zera» o ↔ o := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

theorem boundary (o : Prop) (h : test «rav-zera» o) :
    test «rava» o ∧ ¬test «rav-zera» (¬o) := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

end Talmud.BirdIntentCountermodel
