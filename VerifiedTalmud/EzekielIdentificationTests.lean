import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 92b:5-7. Rav identifies Ezekiel’s group with descendants of Ephraim who miscalculated the end. Samuel identifies deniers of resurrection.
MODEL: Compare candidate descriptions, not historical membership. No exclusivity between ancestry and belief assumed.
-/
namespace Talmud.EzekielIdentificationTests
open Catalog

def test (v : Person) (ephraim error denial : Prop) := v=«rav» ∧ ephraim ∧ error ∨ v=«shmuel-(amora)» ∧ denial

theorem criterion (e a d : Prop) :
    test «shmuel-(amora)» e a d ∧ ¬test «rav» e a d ↔ d ∧ (¬e ∨ ¬a) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (e d : Prop) :
    (test «rav» e True d ↔ test «shmuel-(amora)» e True d) ∧ (test «rav» e False d ↔ test «shmuel-(amora)» e False d) ↔ ¬e ∧ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.EzekielIdentificationTests
