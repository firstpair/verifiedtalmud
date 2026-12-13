import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:7:2. The toll-collector example distinguishes opposite changes in a declaration of status.
MODEL: Represent first and second claims of sonship and the alternate allowance where service language is customary for sons. Count reversals alone.
-/
namespace Talmud.TollCollectorReversal
open Catalog

def test (a b c : Prop) := (a ∧ ¬b) ∨ (¬a ∧ b ∧ c)

theorem criterion (a b : Prop) :
    test a b True ∧ ¬test a b False ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (q : a ↔ ¬b) :
    (test a b c ∧ test b a c) ↔ c := by
  simp [test] at * <;> grind

end Talmud.TollCollectorReversal
