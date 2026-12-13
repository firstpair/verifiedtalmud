import VerifiedTalmud.Catalog

namespace Talmud.TeachersStoredItem
open Catalog

/- SOURCE: Shabbat 78a:7.
MODELING: Abaye's case is the pupil clearing space for the teacher. Limit the test to general importance and evidence of the teacher's own storage. -/

def rule (p : Person) (publicValue : Prop) (stored : Prop) (liable : Prop) := p=abaye ∧ (liable ↔ publicValue ∨ stored)

theorem evidenceFromLiability (publicValue : Prop) (stored : Prop) (liable : Prop) : rule abaye publicValue stored liable → ¬publicValue → (liable ↔ stored) := by
  unfold rule at *
  grind

theorem whenStorageIsImmaterial (publicValue : Prop) (liable : Prop) : rule abaye publicValue True liable ∧ rule abaye publicValue False liable ↔ publicValue ∧ liable := by
  unfold rule at *
  grind

end Talmud.TeachersStoredItem
