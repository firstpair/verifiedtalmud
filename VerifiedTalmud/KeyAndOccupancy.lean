import VerifiedTalmud.Catalog

namespace Talmud.KeyAndOccupancy
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:2:9–10.
MODELING: Test the qualification attributed to Rabbi Shimon for the tenant's removal duty. Treat entry as necessary in this branch, leaving key delivery alone as the separate question raised below. -/

def entry (entered : Prop) := entered

def joined (p : Person) (entered : Prop) (key : Prop) := p=«shimon-bar-yochai» ∧ entered ∧ key

theorem missingDelivery (entered : Prop) (key : Prop) : ¬(entry entered ↔ joined «shimon-bar-yochai» entered key) ↔ entered ∧ ¬key := by
  unfold entry joined at *
  grind

theorem questionOfSufficiency (entered : Prop) (key : Prop) : key → (¬(joined «shimon-bar-yochai» entered key ↔ key) ↔ ¬entered) := by
  unfold joined at *
  grind

end Talmud.KeyAndOccupancy
