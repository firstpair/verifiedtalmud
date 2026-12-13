import VerifiedTalmud.Catalog

namespace Talmud.MarketMusaph
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:6:2–3.
MODELING: Test the inference from Yannai's observed individual prayer as reported by Yohanan. A community in town and inclusion of its market yield local community status. Treat a blanket bar on separate prayer as the tested hypothesis. -/

def observation (p : Person) (town : Prop) (individual : Prop) := p=«rabbi-yochanan-b-napacha» ∧ individual ∧ town

def locality (town : Prop) (marketCounts : Prop) (publicPrayer : Prop) := publicPrayer ↔ town ∧ marketCounts

def bar (publicPrayer : Prop) (individual : Prop) := publicPrayer → ¬individual

theorem whyLocalityMatters (town : Prop) (marketCounts : Prop) (publicPrayer : Prop) (individual : Prop) : observation «rabbi-yochanan-b-napacha» town individual → locality town marketCounts publicPrayer → (¬bar publicPrayer individual ↔ marketCounts) := by
  unfold observation locality bar at *
  grind

theorem noInferenceFromPrayerAlone (town : Prop) (marketCounts : Prop) (individual : Prop) : observation «rabbi-yochanan-b-napacha» town individual → ¬marketCounts → locality town marketCounts False ∧ bar False individual := by
  unfold observation locality bar at *
  grind

end Talmud.MarketMusaph
