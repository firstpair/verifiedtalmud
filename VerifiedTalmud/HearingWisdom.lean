import VerifiedTalmud.Catalog
/-! 20b:10–11. Record the contrast as a difference between lists of words adduced by Jonathan. Absence from a list does not itself establish absence of a quality. Issachar stands for the descendants in the verse. -/
namespace Talmud.HearingWisdom
open Catalog

def explicit (speaker group : Person) := speaker = «rabbi-yonatan» ∧ group = «issachar»
def compatible (actual : Person → Prop) := ∀ p, explicit «rabbi-yonatan» p → actual p

theorem evidence (f : Person → Prop) : compatible f ↔ f «issachar» := by
  simp [compatible,explicit]

theorem omission : ∃ f g : Person → Prop, compatible f ∧ compatible g ∧ f «moses» ∧ ¬ g «moses» := by
  refine ⟨fun _ => True,fun p => p = «issachar»,?_⟩
  simp [evidence,show «moses» ≠ «issachar» by decide]

theorem explicitDifference : explicit «rabbi-yonatan» «issachar» ∧ ¬ explicit «rabbi-yonatan» «moses» := by
  unfold explicit
  decide

end Talmud.HearingWisdom
