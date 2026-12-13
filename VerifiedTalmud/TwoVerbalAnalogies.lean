import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 52a:10-11. Eleazar proposes deriving the same interpretation from the sons of Aaron instead of the assembly of Korah.
MODEL: Treat each verbal analogy as requiring a parallel expression and an accepted reading of the precedent. Test independence of the arguments without deciding which reading is right.
-/
namespace Talmud.TwoVerbalAnalogies
open Catalog

def test (v : Person) (aaron korahMatch korahReading sonsMatch sonsReading : Prop) := v=«rabbi-elazar-b-pedat» ∧ (aaron ∧ sonsMatch ∧ sonsReading ∨ ¬aaron ∧ korahMatch ∧ korahReading)

theorem criterion (a b c d : Prop) :
    test «rabbi-elazar-b-pedat» True a b c d ∧ ¬test «rabbi-elazar-b-pedat» False a b c d ↔ c ∧ d ∧ (¬a ∨ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (b d : Prop) :
    (test «rabbi-elazar-b-pedat» True True b True d ↔ test «rabbi-elazar-b-pedat» False True b True d) ↔ (b ↔ d) := by
  simp [test] at * <;> grind

end Talmud.TwoVerbalAnalogies
