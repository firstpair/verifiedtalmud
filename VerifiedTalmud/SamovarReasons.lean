import VerifiedTalmud.Catalog

namespace Talmud.SamovarReasons
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:14.
MODELING: Compare two offered reasons for the ban on the uncleared vessel. Test the contact and airflow explanations separately without deciding which is authoritative. -/

def airflow (p : Person) (cleared : Prop) (draft : Prop) (combustion : Prop) := p=«hanina-son-of-rabbi-hillel» ∧ ¬cleared ∧ draft ∧ combustion

def touch (cleared : Prop) (contact : Prop) := ¬cleared ∧ contact

theorem independentExplanation (cleared : Prop) (contact : Prop) (draft : Prop) (combustion : Prop) : airflow «hanina-son-of-rabbi-hillel» cleared draft combustion ∧ ¬touch cleared contact ↔ ¬cleared ∧ draft ∧ combustion ∧ ¬contact := by
  unfold airflow touch at *
  grind

theorem effectOfClearing (cleared : Prop) (contact : Prop) (draft : Prop) (combustion : Prop) : contact ∨ (draft ∧ combustion) → (¬airflow «hanina-son-of-rabbi-hillel» cleared draft combustion ∧ ¬touch cleared contact ↔ cleared) := by
  unfold airflow touch at *
  grind

end Talmud.SamovarReasons
