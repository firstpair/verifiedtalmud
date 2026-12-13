import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 38b:9-10. Abaye excludes payment to the father after death. Rava’s initial question considers two candidates.
MODEL: Test the initial recipient alternatives only, without resolving the subsequent reformulation.
-/
namespace Talmud.PaternalRecipient
open Catalog

def test (v : Person) (father son : Prop) := if v=«abaye» then ¬father else ¬(father ↔ son)

theorem joint (f s : Prop) :
    (test «abaye» f s ∧ test «rava» f s) ↔ ¬f ∧ s := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem missing (f s : Prop) :
    (test «abaye» f s ∧ ¬test «rava» f s) ↔ ¬f ∧ ¬s := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.PaternalRecipient
