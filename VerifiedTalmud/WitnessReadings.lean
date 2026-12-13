import VerifiedTalmud.Catalog

namespace Talmud.WitnessReadings
open Catalog
set_option autoImplicit false

def warnings (p : Person) (a b : Prop) := p=«rabbi-yose-b-yehudah» ∧ (a ∧ b)

theorem evidence (a b : Prop) (x : ¬ warnings «rabbi-yose-b-yehudah» a b) (h : a ∨ b) : (a ↔ ¬b) ∧ ¬(a ∧ b) := by
  unfold warnings at *
  grind

theorem independent : (∃ a b i : Prop, warnings «rabbi-yose-b-yehudah» a b ∧ i) ∧ (∃ a b i : Prop, ¬i ∧ a ∧ ¬ warnings «rabbi-yose-b-yehudah» a b) := by
  refine ⟨⟨True, True, True, ?_⟩, ⟨True, False, False, ?_⟩⟩ <;> simp [warnings]

end Talmud.WitnessReadings
