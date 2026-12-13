import VerifiedTalmud.Catalog

namespace Talmud.NoveltyObjection
open Catalog

/- SOURCE: Shabbat 30b:9.
MODELING: Gamliel’s chicken analogy addresses a novelty objection to the daily pattern. It does not establish the predicted event itself. Jeremiah is cited as 31:8 in Hebrew, 31:7 in English. -/

def analogy (p : Person) (dailyPattern : Prop) (newPattern : Prop) := p=«rabban-gamliel» ∧ dailyPattern ∧ (dailyPattern → ¬newPattern)

def objection (proposed : Prop) (newPattern : Prop) := proposed → newPattern

theorem defeatedPremise (dailyPattern : Prop) (proposed : Prop) (newPattern : Prop) : analogy «rabban-gamliel» dailyPattern newPattern → proposed → ¬objection proposed newPattern := by
  unfold analogy objection at *
  grind

theorem analogyLimited (dailyPattern : Prop) (newPattern : Prop) : analogy «rabban-gamliel» dailyPattern newPattern → objection False newPattern ∧ ¬newPattern := by
  unfold analogy objection at *
  grind

end Talmud.NoveltyObjection
