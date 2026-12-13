import VerifiedTalmud.Catalog

namespace Talmud.FormsOfWant
open Catalog

/- SOURCE: Nedarim 41a:1–2.
MODELING: Compare Rav's deprivation of lamp and table with Rav Nahman's lack of understanding. Use Abaye's tradition only as a necessary condition for being called poor. -/

def material (p : Person) (lamp : Prop) (table : Prop) := p=rav ∧ ¬lamp ∧ ¬table

def intellectual (p : Person) (wisdom : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬wisdom

def tradition (p : Person) (wisdom : Prop) (poor : Prop) := p=abaye ∧ (poor → ¬wisdom)

theorem priorityOfUnderstanding (lamp : Prop) (table : Prop) (wisdom : Prop) (poor : Prop) : material rav lamp table → tradition abaye wisdom poor → poor → intellectual «rav-nachman-b-yaakov» wisdom := by
  unfold material intellectual tradition at *
  grind

theorem separatingTheReadings (lamp : Prop) (table : Prop) (wisdom : Prop) (poor : Prop) : material rav lamp table → wisdom → tradition abaye wisdom poor → ¬intellectual «rav-nachman-b-yaakov» wisdom ∧ ¬poor := by
  unfold material intellectual tradition at *
  grind

end Talmud.FormsOfWant
