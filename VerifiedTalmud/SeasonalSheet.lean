import VerifiedTalmud.Catalog

namespace Talmud.SeasonalSheet
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:1:5.
MODELING: Hoshaia’s two stated reasons for covering a swarm. Treat the seasonal settings as complementary and test those grounds alone. -/

def ground (p : Person) (summer : Prop) (sun : Prop) (rain : Prop) := p=«rabbi-oshaya» ∧ ((summer ∧ sun) ∨ (¬summer ∧ rain))

theorem seasonInvariant (sun : Prop) (rain : Prop) : ground «rabbi-oshaya» True sun rain ∧ ground «rabbi-oshaya» False sun rain ↔ sun ∧ rain := by
  unfold ground at *
  grind

theorem weatherDifference (summer : Prop) (sun : Prop) (rain : Prop) : ¬(ground «rabbi-oshaya» summer sun rain ↔ ground «rabbi-oshaya» (¬summer) sun rain) ↔ ¬(sun ↔ rain) := by
  unfold ground at *
  grind

end Talmud.SeasonalSheet
