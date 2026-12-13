import VerifiedTalmud.Catalog

namespace Talmud.FestivalStones
open Catalog

/- SOURCE: Beitzah 12a:5–9.
MODELING: Yosef tests Rabba’s suggestion against stones. The bridge from removing the general restriction to disagreement about stones is a premise. -/

def festivalStones (p : Person) (general : Prop) (bridge : Prop) (stones : Prop) := p=«rav-yosef-b-chiyya» ∧ ((general ∧ bridge → stones))

theorem criterion (general : Prop) (bridge : Prop) (stones : Prop) (h : festivalStones «rav-yosef-b-chiyya» general bridge stones) (b : bridge) (s : ¬stones) : ¬general := by
  unfold festivalStones at *
  grind

theorem consequence (bridge : Prop) : festivalStones «rav-yosef-b-chiyya» True bridge False ↔ ¬bridge := by
  unfold festivalStones at *
  grind

end Talmud.FestivalStones
