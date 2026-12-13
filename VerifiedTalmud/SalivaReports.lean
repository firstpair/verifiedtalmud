import VerifiedTalmud.Catalog

namespace Talmud.SalivaReports
open Catalog

/- SOURCE: Eruvin 99a:10–15.
MODELING: Under Johanan’s reversal Judah has the unconditional impurity verdict. Under Lakish’s alternative preserve the turning condition, restricting the unconditional walking clause to phlegm. The final citation challenges this restriction. -/

def impure (reader : Person) (turned : Prop) := reader=«rabbi-yochanan-b-napacha» ∨ turned
def walkBan (reader : Person) (phlegm : Prop) := reader=«rabbi-yochanan-b-napacha» ∨ phlegm

theorem separate (t p : Prop) : ((impure «rabbi-yochanan-b-napacha» t ↔ impure «rabbi-shimon-b-lakish» t) ∧ ¬(walkBan «rabbi-yochanan-b-napacha» p ↔ walkBan «rabbi-shimon-b-lakish» p)) ↔ t ∧ ¬p := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold impure walkBan; grind

theorem citation (r : Person) : (walkBan r True ∧ walkBan r False) ↔ r=«rabbi-yochanan-b-napacha» := by
  unfold walkBan; grind

end Talmud.SalivaReports
