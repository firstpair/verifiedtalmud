import VerifiedTalmud.Catalog

namespace Talmud.ReturningRain
open Catalog

/- SOURCE: Yoma 53b:7–8.
MODELING: Distinguish the High Priest's request from an exceptionless guarantee that rain never stops for a traveler. Test that stronger reading against the two narrated changes around Rabbi Hanina ben Dosa's prayers. No general causal law is assumed. -/

def travel (p : Person) (onRoad : Prop) (rainFirst : Prop) (rainNext : Prop) := p=«rabbi-chanina-b-dosa» ∧ onRoad ∧ rainFirst ∧ ¬rainNext

def home (p : Person) (rainNext : Prop) (rainLast : Prop) := p=«rabbi-chanina-b-dosa» ∧ ¬rainNext ∧ rainLast

def guarantee (onRoad : Prop) (rainFirst : Prop) (rainNext : Prop) := onRoad → rainFirst → rainNext

theorem counterexampleOnTheRoad (onRoad : Prop) (rainFirst : Prop) (rainNext : Prop) : travel «rabbi-chanina-b-dosa» onRoad rainFirst rainNext → ¬guarantee onRoad rainFirst rainNext := by
  unfold travel guarantee at *
  grind

theorem limitsOfEndpointEvidence (onRoad : Prop) (rainFirst : Prop) (rainNext : Prop) (rainLast : Prop) : travel «rabbi-chanina-b-dosa» onRoad rainFirst rainNext → home «rabbi-chanina-b-dosa» rainNext rainLast → (rainFirst ↔ rainLast) ∧ guarantee onRoad rainFirst rainLast ∧ ¬guarantee onRoad rainFirst rainNext := by
  unfold travel home guarantee at *
  grind

end Talmud.ReturningRain
