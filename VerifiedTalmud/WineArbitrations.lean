import VerifiedTalmud.Catalog

namespace Talmud.WineArbitrations
open Catalog

/- SOURCE: Pesachim 20b:23–24.
MODELING: Compare the two versions of Rabbi Ishmael son of Rabbi Yose's proposed compromise for impure terumah wine. Restrict to paired locations and ages. -/

def location (p : Person) (house : Prop) (sprinkle : Prop) := p=«rabbi-yishmael-b-yose» ∧ (sprinkle ↔ house)

def age (p : Person) (oldWine : Prop) (sprinkle : Prop) := p=«rabbi-yishmael-b-yose» ∧ (sprinkle ↔ oldWine)

theorem distinguishingReports (house : Prop) (oldWine : Prop) (sprinkle : Prop) : ¬(location «rabbi-yishmael-b-yose» house sprinkle ↔ age «rabbi-yishmael-b-yose» oldWine sprinkle) ↔ ¬(house ↔ oldWine) := by
  unfold location age at *
  grind

theorem jointNegativeVerdict (house : Prop) (oldWine : Prop) (sprinkle : Prop) : ¬sprinkle → (location «rabbi-yishmael-b-yose» house sprinkle ∧ age «rabbi-yishmael-b-yose» oldWine sprinkle ↔ ¬house ∧ ¬oldWine) := by
  unfold location age at *
  grind

end Talmud.WineArbitrations
