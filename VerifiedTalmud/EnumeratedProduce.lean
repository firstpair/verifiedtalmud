import VerifiedTalmud.Catalog

namespace Talmud.EnumeratedProduce
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:1:2–3.
MODELING: Lakish’s restriction to doubtful produce and Yohanan’s wider exemption. Listed refers only to the named kinds under discussion. -/

def narrow (p : Person) (listed : Prop) (certain : Prop) := p=«rabbi-shimon-b-lakish» ∧ listed ∧ ¬certain

def wide (p : Person) (listed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ listed

theorem certainDifference (listed : Prop) (certain : Prop) : wide «rabbi-yochanan-b-napacha» listed ∧ ¬narrow «rabbi-shimon-b-lakish» listed certain ↔ listed ∧ certain := by
  unfold narrow wide at *
  grind

theorem sensitivity (listed : Prop) (certain : Prop) : ¬(narrow «rabbi-shimon-b-lakish» listed certain ↔ narrow «rabbi-shimon-b-lakish» listed (¬certain)) ↔ wide «rabbi-yochanan-b-napacha» listed := by
  unfold narrow wide at *
  grind

end Talmud.EnumeratedProduce
