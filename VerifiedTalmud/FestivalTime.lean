import VerifiedTalmud.Catalog

namespace Talmud.FestivalTime
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the dwelling blessing already said on
the first night from the mention of time at nightfall. -/
def due (p : Person) (nightfall : Prop) := p = «rebbi-zevida» ∧ nightfall
def repeatNeeded (firstSaid : Prop) := ¬firstSaid

theorem distinct (said night : Prop) :
    (due «rebbi-zevida» night ∧ ¬repeatNeeded said) ↔ night ∧ said := by
  simp [due,repeatNeeded]

theorem uniform_impossible :
    ¬∃ f : Prop → Prop, ∀ said night : Prop, f said ↔ due «rebbi-zevida» night := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [due] at a b
  exact b a

theorem conflict_condition (night said : Prop) :
    (due «rebbi-zevida» night ↔ repeatNeeded said) ↔ (night ↔ ¬said) := by
  simp [due,repeatNeeded]

end Talmud.FestivalTime
