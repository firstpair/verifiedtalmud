import VerifiedTalmud.Catalog

namespace Talmud.RejoicingSong
open Catalog

/- SOURCE: Sukkah 51a:7.
MODELING: Under Yirmeya bar Abba’s account all concede the offering song. Compare the two positions by allowing or denying the additional rejoicing ground. -/

def overrideSong (p : Person) (service : Prop) (rejoicing : Prop) (allow : Prop) := p=«rav-yirmeyah-b-abba» ∧ (service ∨ (rejoicing ∧ allow))

theorem criterion (service : Prop) (rejoicing : Prop) : overrideSong «rav-yirmeyah-b-abba» service rejoicing True ∧ ¬overrideSong «rav-yirmeyah-b-abba» service rejoicing False ↔ rejoicing ∧ ¬service := by
  unfold overrideSong at *
  grind

theorem consequence (service : Prop) (rejoicing : Prop) : overrideSong «rav-yirmeyah-b-abba» service rejoicing True ∧ overrideSong «rav-yirmeyah-b-abba» service rejoicing False ↔ service := by
  unfold overrideSong at *
  grind

end Talmud.RejoicingSong
