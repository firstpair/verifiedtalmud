import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63a:8-9. Rava reads the need for action and the breach of Torah in opposite explanatory directions.
MODEL: Treat each reading as its own implication between two propositions. This comparison of logical forms is not a universal license to breach law.
-/
namespace Talmud.VerseDirectionTests
open Catalog

def test (v : Person) (b a r : Prop) := v=«rava» ∧ ((r ∧ (b → a) ∨ ¬r ∧ (a → b)))

theorem criterion (b a : Prop) :
    test «rava» b a True ∧ test «rava» b a False ↔ (a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (b a : Prop) :
    test «rava» b a False ∧ ¬test «rava» b a True ↔ b ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.VerseDirectionTests
