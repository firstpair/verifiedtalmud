import VerifiedTalmud.Catalog

namespace Talmud.ColdDishGrapes
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 4:1:9–10.
MODELING: Model Rav's cup and serving-dish distinction with an independent trigger for heat. Restrict to one of the two destinations. Exclude the later empty-pot dispute. -/

def rule (p : Person) (cup : Prop) (heat : Prop) (liable : Prop) := p=rav ∧ (liable ↔ cup ∨ heat)

def choice (cup : Prop) (dish : Prop) := ¬(cup ↔ dish)

theorem whyAColdDish (cup : Prop) (dish : Prop) (heat : Prop) (liable : Prop) : choice cup dish → rule rav cup heat liable → dish → (¬liable ↔ ¬heat) := by
  unfold rule choice at *
  grind

theorem heatMasksDestination (cup : Prop) (dish : Prop) (heat : Prop) (liable : Prop) : rule rav cup heat liable → choice cup dish → (rule rav dish heat liable ↔ heat) := by
  unfold rule choice at *
  grind

end Talmud.ColdDishGrapes
