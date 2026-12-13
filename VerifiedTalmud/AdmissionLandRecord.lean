import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:16. Ameimar and Mar Zutra differ over documenting a land admission without acquisition.
MODEL: Treat a formal acquisition as sufficient in the otherwise eligible cases and compare the two property classes.
-/
namespace Talmud.AdmissionLandRecord
open Catalog

def test (v : Person) (l q : Prop) := v=«amemar» ∧ q ∨ v=«mar-zutra» ∧ (l ∨ q)

theorem criterion (l q : Prop) :
    test «mar-zutra» l q ∧ ¬test «amemar» l q ↔ l ∧ ¬q := by
  simp [test,«amemar»,«mar-zutra»] at * <;> grind

theorem boundary (l q : Prop) :
    ((test «amemar» l q ↔ test «amemar» l True) ∧ (test «mar-zutra» l q ↔ test «mar-zutra» l True)) ↔ q := by
  simp [test,«amemar»,«mar-zutra»] at * <;> grind

end Talmud.AdmissionLandRecord
