import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39b:6-7. Rabbi Yehoshua ben Levi derives the permissibility of the householder’s gift from his own table.
MODEL: Use implications from a gift to household food and from household food to permissibility. The separate sale rule for the listed products requires an expert.
-/
namespace Talmud.SyrianGiftInference
open Catalog

def test (v : Person) (g h t : Prop) := v=«rabbi-yehoshua-b-levi» ∧ ((g → h) ∧ (h → t))

theorem criterion (g t : Prop) :
    (∃ h : Prop, test «rabbi-yehoshua-b-levi» g h t) ↔ (g → t) := by
  constructor
  · rintro ⟨x,q⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨g,?_⟩
    simp [test] at * <;> grind

theorem boundary (g h : Prop) (q : test «rabbi-yehoshua-b-levi» g h False) :
    ¬g ∧ ¬h ∧ test «rabbi-yehoshua-b-levi» False False True := by
  simp [test] at * <;> grind

end Talmud.SyrianGiftInference
