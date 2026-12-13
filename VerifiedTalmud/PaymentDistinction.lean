import VerifiedTalmud.Catalog

namespace Talmud.PaymentDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:6:5.
MODELING: The contrast attributed to Lakish’s analysis. Compare the two payment exclusions on an otherwise payable claim, treating the lesser sanction as an additional bar. -/

def first (excision : Prop) := ¬excision

def second (p : Person) (excision : Prop) (lesser : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬excision ∧ ¬lesser

theorem paymentGap (excision : Prop) (lesser : Prop) : first excision ∧ ¬second «rabbi-shimon-b-lakish» excision lesser ↔ lesser ∧ ¬excision := by
  unfold first second at *
  grind

theorem commonDenial (excision : Prop) (lesser : Prop) : ¬first excision ∧ ¬second «rabbi-shimon-b-lakish» excision lesser ↔ excision := by
  unfold first second at *
  grind

end Talmud.PaymentDistinction
