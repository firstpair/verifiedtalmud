import VerifiedTalmud.Catalog

namespace Talmud.BoardDuplication
open Catalog

/- SOURCE: Sukkah 15a:6–7.
MODELING: Represent Yohanan's account of Meir's earlier prohibition by the utensils concern for planed boards. Compare explanation by the same roof decree as the later clause. -/

def earlier (p : Person) (planed : Prop) (utensils : Prop) := p=«rabbi-yochanan-b-napacha» ∧ planed ∧ utensils

def later (roof : Prop) := roof

theorem apparentRepetition (planed : Prop) (utensils : Prop) (roof : Prop) : earlier «rabbi-yochanan-b-napacha» planed utensils ∧ ¬later roof ↔ planed ∧ utensils ∧ ¬roof := by
  unfold earlier later at *
  grind

theorem identicalDecisions (utensils : Prop) (roof : Prop) : (∀ b : Prop, earlier «rabbi-yochanan-b-napacha» b utensils ↔ later roof) ↔ ¬utensils ∧ ¬roof := by
  unfold earlier later
  constructor
  · intro h; have h₁ := h False; have h₂ := h True; grind
  · grind

end Talmud.BoardDuplication
