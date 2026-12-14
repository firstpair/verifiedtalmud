import VerifiedTalmud.Catalog

namespace Talmud.SharedWineDeposit
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:12:3.
MODELING: Compare two possible qualifications of the stated permission. Assume either concern independently or both together could have been proposed as a bar. Shared denotes the described setting including absence of the local libation practice. -/

def teaching (shared : Prop) := shared

def strict (shared : Prop) (openJars : Prop) (outsiders : Prop) := shared ∧ ¬openJars ∧ ¬outsiders

def paired (shared : Prop) (openJars : Prop) (outsiders : Prop) := shared ∧ ¬(openJars ∧ outsiders)

theorem strongestCase (shared : Prop) (openJars : Prop) (outsiders : Prop) : teaching shared ∧ ¬paired shared openJars outsiders ↔ shared ∧ openJars ∧ outsiders := by
  unfold teaching paired at *
  grind

theorem whyBothClausesCount (shared : Prop) (openJars : Prop) (outsiders : Prop) : ¬(strict shared openJars outsiders ↔ paired shared openJars outsiders) ↔ shared ∧ ¬(openJars ↔ outsiders) := by
  unfold strict paired at *
  grind

end Talmud.SharedWineDeposit
