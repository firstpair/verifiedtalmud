import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 36a:6-7. Rav extends Daniel’s personal resolve about oil to public instruction. Shmuel does not.
MODEL: Compare inclusion by resolve or instruction only, without deciding later enactments.
-/
namespace Talmud.DanielsPublicScope
open Catalog

def test (v : Person) (daniel community : Prop) := v=«rav» ∧ (daniel ∨ community) ∨ v=«shmuel-(amora)» ∧ daniel

theorem criterion (d c : Prop) :
    test «rav» d c ∧ ¬test «shmuel-(amora)» d c ↔ c ∧ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c : Prop) :
    (∀ d : Prop, test «rav» d c ↔ test «shmuel-(amora)» d c) ↔ ¬c := by
  constructor
  · intro h
    simpa [test,«rav»,«shmuel-(amora)»] using h False
  · intro h d
    simp [test,«rav»,«shmuel-(amora)»,h]

end Talmud.DanielsPublicScope
