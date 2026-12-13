import VerifiedTalmud.Catalog

namespace Talmud.BostraLeave
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:1:17.
MODELING: Yohanan initially addresses danger and leaves honor open. Eleazar reads the later parting blessing as permission. -/

def first (p : Person) (danger : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (danger → allowed)

def later (p : Person) (blessing : Prop) (allowed : Prop) := p=«rabbi-elazar-b-pedat» ∧ (blessing → allowed)

theorem supplement (danger : Prop) (blessing : Prop) (allowed : Prop) : first «rabbi-yochanan-b-napacha» danger allowed ∧ ¬later «rabbi-elazar-b-pedat» blessing allowed ↔ ¬danger ∧ blessing ∧ ¬allowed := by
  unfold first later at *
  grind

theorem denialConsequence (danger : Prop) (blessing : Prop) (allowed : Prop) : first «rabbi-yochanan-b-napacha» danger allowed → later «rabbi-elazar-b-pedat» blessing allowed → ¬allowed → ¬(danger ∨ blessing) := by
  unfold first later at *
  grind

end Talmud.BostraLeave
