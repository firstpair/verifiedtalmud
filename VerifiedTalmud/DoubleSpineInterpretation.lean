import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24a:12-14. Rav and Shmuel associate the existence of an independent creature with two different status decisions.
MODEL: Track independent existence, recognition in the human case and permission in the animal case as the reported bundle, not biological evidence.
-/
namespace Talmud.DoubleSpineInterpretation
open Catalog

def test (v : Person) (e h p : Prop) := v=«rav» ∧ ¬e ∧ ¬h ∧ ¬p ∨ v=«shmuel-(amora)» ∧ e ∧ h ∧ p

theorem criterion (e h p : Prop) :
    test «rav» e h p ∨ test «shmuel-(amora)» e h p ↔ (e ↔ h) ∧ (h ↔ p) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (e h p : Prop) (q : test «rav» e h p ∨ test «shmuel-(amora)» e h p) :
    ¬test «rav» (¬e) h p ∧ ¬test «shmuel-(amora)» (¬e) h p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DoubleSpineInterpretation
