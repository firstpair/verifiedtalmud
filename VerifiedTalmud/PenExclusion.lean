import VerifiedTalmud.Catalog

namespace Talmud.PenExclusion
open Catalog
set_option autoImplicit false

def screen (p : Person) (t a h i : Prop) := p=«rabbi-shimon-b-yehudah» ∧ (((t ∨ a) → ¬i) ∧ (h → i))

theorem incompatibility (t a h i : Prop) (x : screen «rabbi-shimon-b-yehudah» t a h i) (u : t ∨ a) : ¬h ∧ ¬i := by
  unfold screen at *
  grind

theorem consistent (t a h : Prop) : (∃ i : Prop, screen «rabbi-shimon-b-yehudah» t a h i) ↔ (h → ¬t ∧ ¬a) := by
  unfold screen at *
  constructor
  · rintro ⟨i,hi⟩
    grind
  · intro x
    exact ⟨h, by grind⟩

end Talmud.PenExclusion
