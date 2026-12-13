import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:1:6. Rav is quoted as requiring observation or service before a pronouncement.
MODEL: Retain only the training alternatives shared by the competing glosses about the setting of speech. Neither is modeled as independently conferring permission.
-/
namespace Talmud.ChariotTrainingPrerequisite
open Catalog

def test (v : Person) (p o s : Prop) := v=«rav» ∧ ((p → o ∨ s))

theorem criterion (o s : Prop) :
    (test «rav» True o s ∧ ¬test «rav» True o False) ↔ s ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (p o : Prop) :
    (∀ s : Prop, test «rav» p o s) ↔ (p → o) := by
  constructor
  · exact fun h q => ((h False).2 q).resolve_right id
  · exact fun h s => ⟨rfl,fun q => Or.inl (h q)⟩

end Talmud.ChariotTrainingPrerequisite
