import VerifiedTalmud.Catalog
/-! Nazir 23b:6. SOURCE: Jael and the women in the tent. MODEL:
keep the subject of the blessing separate from the four exemplars. No ranking
or generalization about the people is assumed. -/
namespace Talmud.TentBlessing
open Catalog

def compared (p q : Person) :=
  p = «yael» ∧ q ∈ [«sarah»,«rebecca»,«rachel»,«leah»]

theorem subject (p : Person) : (∃ q, compared p q) ↔ p = «yael» := by
  constructor
  · rintro ⟨_,h⟩
    exact h.1
  · rintro rfl
    exact ⟨«sarah»,rfl,by decide⟩

theorem apart : ¬compared «yael» «yael» := by unfold compared; decide

theorem noReturn (p q : Person) (h : compared p q) : ¬compared q p := by
  rintro ⟨e,k⟩
  exact apart ⟨rfl,h.1 ▸ k⟩

theorem pair : compared «yael» «rachel» ∧ compared «yael» «leah» ∧ «rachel» ≠ «leah» := by
  unfold compared
  decide

end Talmud.TentBlessing
