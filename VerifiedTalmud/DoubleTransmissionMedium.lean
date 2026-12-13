import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 60b:5. Rabbi Yehuda bar Nahmani reconciles the two clauses by forbidding exchange of media.
MODEL: Do not identify the expositor with a similarly named catalog entry. Require at least one mode for an item classified as written or oral.
-/
namespace Talmud.DoubleTransmissionMedium
open Catalog

def test (w r o : Prop) := (r ∨ o) ∧ (w → ¬o) ∧ (¬w → ¬r)

theorem criterion (w r o : Prop) :
    test w r o ↔ (w ↔ r) ∧ (r ↔ ¬o) := by
  simp [test] at * <;> grind

theorem boundary (w z r o : Prop) (h : test w r o) :
    test z r o ↔ (w ↔ z) := by
  simp [test] at * <;> grind

end Talmud.DoubleTransmissionMedium
