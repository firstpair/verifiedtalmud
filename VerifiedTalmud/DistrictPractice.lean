import VerifiedTalmud.Catalog

namespace Talmud.DistrictPractice
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:3:8.
MODELING: Follow Abba Shaul’s reported eating patterns as transmitted, including the surprising reversal. Tithe means eating second tithe, not permission. -/

def patternCase (p : Person) (upper : Prop) (fellow : Prop) (tithe : Prop) := p=«abba-shaul» ∧ (tithe ↔ (upper ↔ fellow))

theorem districtIdentification (upper : Prop) (fellow : Prop) (tithe : Prop) : patternCase «abba-shaul» upper fellow tithe → tithe → (fellow ↔ upper) := by
  unfold patternCase at *
  grind

theorem pairedReversal (upper : Prop) (fellow : Prop) (tithe : Prop) : patternCase «abba-shaul» upper fellow tithe ↔ patternCase «abba-shaul» (¬upper) (¬fellow) tithe := by
  unfold patternCase at *
  grind

end Talmud.DistrictPractice
