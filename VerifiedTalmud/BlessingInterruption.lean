import VerifiedTalmud.Catalog

namespace Talmud.BlessingInterruption
open Catalog
set_option autoImplicit false

def interrupt (p : Person) (m g : Prop) := p=«rav» ∧ (m → g) ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬g

theorem tension (m g : Prop) (h : interrupt «rav» m g) (y : interrupt «rabbi-yehudah-b-ilai» m g) : ¬m ∧ ¬g := by
  have distinct : «rav» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold interrupt at *
  grind

theorem disjoint (m : Prop) : (∃ g : Prop, interrupt «rav» m g ∧ interrupt «rabbi-yehudah-b-ilai» m g) ↔ ¬m := by
  have distinct : «rav» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold interrupt
  constructor
  · rintro ⟨g, h⟩
    grind
  · intro h
    exact ⟨False, Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, id⟩⟩

end Talmud.BlessingInterruption
