import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 72b:7. The Mishnah distinguishes failure of first-stage and second-stage testimony.
MODEL: Flags mark validity of each pair. A selector tests proof of the additional event as opposed to the initial taking.
-/
namespace Talmud.WitnessDependencyChain
open Catalog

def test (a b s : Prop) := a ∧ (s → b)

theorem criterion (a b : Prop) :
    test a b False ∧ ¬test a b True ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (test a b True ↔ test a (¬b) True) ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.WitnessDependencyChain
