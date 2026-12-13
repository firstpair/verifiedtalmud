import VerifiedTalmud.Catalog

namespace Talmud.StoragePresumption
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:1:2.
MODELING: Shimon ben Elazar attributes an unstated purpose to the first storer, the Rabbis to the second carrier. Compare the two presumptions for the small quantity case. -/

def storagePresumption (p : Person) (explicitFirst : Prop) (explicitSecond : Prop) := p=«rabbi-shimon-b-elazar» ∧ (explicitFirst ∨ (¬explicitFirst ∧ ¬explicitSecond))

theorem criterion (explicitFirst : Prop) (explicitSecond : Prop) : storagePresumption «rabbi-shimon-b-elazar» explicitFirst explicitSecond ∧ ¬explicitFirst ↔ ¬explicitFirst ∧ ¬explicitSecond := by
  unfold storagePresumption at *
  grind

theorem consequence (explicitFirst : Prop) (explicitSecond : Prop) (h : explicitFirst ∨ explicitSecond) : storagePresumption «rabbi-shimon-b-elazar» explicitFirst explicitSecond ↔ explicitFirst := by
  unfold storagePresumption at *
  grind

end Talmud.StoragePresumption
