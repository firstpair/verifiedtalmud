import VerifiedTalmud.Catalog

namespace Talmud.BlessingEndpoints
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:7.
MODELING: Encode each endpoint by whether it uses YH rather than the other stated form. Leave דרך אחרת as a separate unnamed outcome, avoiding the English identity gloss. -/

def wise (starts : Prop) (ends : Prop) := starts ∧ ends

def unlearned (starts : Prop) (ends : Prop) := ¬starts ∧ ¬ends

def average (starts : Prop) (ends : Prop) := ¬starts ∧ ends

def other (starts : Prop) (ends : Prop) := starts ∧ ¬ends

theorem reversingOrder (starts : Prop) (ends : Prop) : (average starts ends ∨ other starts ends ↔ ¬(starts ↔ ends)) ∧ (average starts ends ↔ other ends starts) := by
  unfold average other at *
  grind

theorem informationInTheClose (starts : Prop) (ends : Prop) : ends → ¬other starts ends ∧ ¬unlearned starts ends ∧ (wise starts ends ↔ starts) ∧ (average starts ends ↔ ¬starts) := by
  unfold wise unlearned average other at *
  grind

end Talmud.BlessingEndpoints
