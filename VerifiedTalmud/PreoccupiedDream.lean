import VerifiedTalmud.Catalog

namespace Talmud.PreoccupiedDream
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:6:6.
MODELING: Model the restricted dismissal on grounds of prior concern in the reading endorsed by Avin. Silence in other cases does not certify dreams. -/

def dismiss (p : Person) (worried : Prop) (seen : Prop) := p=«rabbi-abun-jerusalem» ∧ seen ∧ worried

theorem limitOfDismissal (worried : Prop) (seen : Prop) : seen ∧ ¬dismiss «rabbi-abun-jerusalem» worried seen ↔ seen ∧ ¬worried := by
  unfold dismiss at *
  grind

theorem testForConcern (worried : Prop) (seen : Prop) : seen → (dismiss «rabbi-abun-jerusalem» worried seen ↔ worried) := by
  unfold dismiss at *
  grind

end Talmud.PreoccupiedDream
