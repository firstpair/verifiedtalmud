import VerifiedTalmud.Catalog

namespace Talmud.PaymentDividingLine
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:1:18.
MODELING: Compare the two impediments to monetary payment under the reconstruction for Lakish, within the cases where compensation is otherwise due. Lesser marks exposure to the lesser sanction. -/

def first (p : Person) (karet : Prop) (obligation : Prop) := p=«rabbi-shimon-b-lakish» ∧ obligation ∧ ¬karet

def second (p : Person) (lesser : Prop) (obligation : Prop) := p=«rabbi-shimon-b-lakish» ∧ obligation ∧ ¬lesser

theorem dividingCase (karet : Prop) (lesser : Prop) (obligation : Prop) : first «rabbi-shimon-b-lakish» karet obligation ∧ ¬second «rabbi-shimon-b-lakish» lesser obligation ↔ obligation ∧ lesser ∧ ¬karet := by
  unfold first second at *
  grind

theorem commonOutcomes (karet : Prop) (lesser : Prop) (obligation : Prop) : obligation → ((first «rabbi-shimon-b-lakish» karet obligation ↔ second «rabbi-shimon-b-lakish» lesser obligation) ↔ (lesser ↔ karet)) := by
  unfold first second at *
  grind

end Talmud.PaymentDividingLine
