import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87b:18-19. The initial inference treats one witness differently when contradicted and when met by silence.
MODEL: Compare a witness-sufficiency explanation with a possible inference from the hearer’s silence. Restrict to the one-witness examples, without asserting the wider result.
-/
namespace Talmud.DenialAndSingleEvidence
open Catalog

def test (d e s : Prop) := ¬d ∧ (e ∨ s)

theorem criterion (d e : Prop) :
    test d e True ∧ ¬test d e False ↔ ¬d ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) (q : test False e s) :
    test False s e ∧ ¬test True e s := by
  simp [test] at * <;> grind

end Talmud.DenialAndSingleEvidence
