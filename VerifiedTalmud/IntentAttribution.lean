import VerifiedTalmud.Catalog

namespace Talmud.IntentAttribution
open Catalog

/- SOURCE: Ketubot 55a:9–10.
MODELING: The proposed attribution to Nathan is tentative. The flags mean endorsement of Elazar ben Azarya and acceptance of the analogy from inferred intent. -/

def intentAttribution (p : Person) (ravView : Prop) (natanView : Prop) (bridge : Prop) := p=«rabbi-natan-habavli» ∧ ((ravView ↔ ¬natanView) ∧ (bridge → natanView))

theorem criterion (ravView : Prop) (natanView : Prop) (bridge : Prop) (h : intentAttribution «rabbi-natan-habavli» ravView natanView bridge) (b : bridge) : natanView ∧ ¬ravView := by
  unfold intentAttribution at *
  grind

theorem consequence (bridge : Prop) : intentAttribution «rabbi-natan-habavli» True False bridge ↔ ¬bridge := by
  unfold intentAttribution at *
  grind

end Talmud.IntentAttribution
