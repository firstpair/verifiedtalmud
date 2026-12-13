import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 119b:7. Rabbi Abbahu attributes the destruction to neglect of morning and evening Shema.
MODEL: Read the cited explanation as a necessary paired omission within this interpretation, without excluding other interpretations.
-/
namespace Talmud.DoubleShemaOmission
open Catalog

def test (v : Person) (d m e : Prop) := v=«rabbi-abahu» ∧ (d → ¬m ∧ ¬e)

theorem criterion (d m e : Prop) (h : test «rabbi-abahu» d m e) :
    m ∨ e → ¬d := by
  simp [test] at * <;> grind

theorem boundary (m e : Prop) :
    test «rabbi-abahu» False m e ∧ (test «rabbi-abahu» True m e ↔ ¬(m ∨ e)) := by
  simp [test] at * <;> grind

end Talmud.DoubleShemaOmission
