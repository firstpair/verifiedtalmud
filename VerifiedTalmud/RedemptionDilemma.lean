import VerifiedTalmud.Catalog

namespace Talmud.RedemptionDilemma
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:9:5.
MODELING: Use Hiyya bar Abba's two obstacles and the treasurer's third-party response. Treat intermediary exchange as avoiding the stated misuse only. Follow the bracketed reading requiring redemption. -/

def objection (p : Person) (eats : Prop) (redeems : Prop) (intermediary : Prop) (misuse : Prop) := p=«rabbi-chiyya-b-abba» ∧ (eats → redeems) ∧ (redeems ∧ ¬intermediary → misuse)

theorem needForExchange (eats : Prop) (redeems : Prop) (intermediary : Prop) (misuse : Prop) : objection «rabbi-chiyya-b-abba» eats redeems intermediary misuse → eats → ¬misuse → redeems ∧ intermediary := by
  unfold objection at *
  grind

theorem withoutAnIntermediary (eats : Prop) (redeems : Prop) : objection «rabbi-chiyya-b-abba» eats redeems False False ↔ ¬eats ∧ ¬redeems := by
  unfold objection at *
  grind

end Talmud.RedemptionDilemma
