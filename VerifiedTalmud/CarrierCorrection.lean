import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:6:1-2. Rabbi Ḥiyya’s baraita excludes the enslaved carrier despite the general endpoints rule for restored competence.
MODEL: Compare the two filters on divorce delivery alone. Do not infer rules for receipt of manumission.
-/
namespace Talmud.CarrierCorrection
open Catalog

def test (v : Person) (start finish enslaved : Prop) := start ∧ finish ∧ (v=«rabbi-chiyya» → ¬enslaved)

theorem counter (s f e : Prop) :
    (s ∧ f ∧ ¬test «rabbi-chiyya» s f e) ↔ s ∧ f ∧ e := by
  simp [test] at * <;> grind

theorem restoration (s e : Prop) :
    (¬test «rabbi-chiyya» s False e ∧ test «rabbi-chiyya» s True e) ↔ s ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.CarrierCorrection
