import VerifiedTalmud.Catalog

namespace Talmud.DistinctRecipients
open Catalog

/- SOURCE: Yevamot 86a:14.
MODELING: Test Akiva's two distributions only. Priest and Levite are the distinct recipient classes of the baraita. No continuation of Eleazar ben Azarya's unfinished clause is supplied. -/

def suitable (p : Person) (priest : Prop) (levite : Prop) (teruma : Prop) := p=Person.akiva ∧ ((teruma ∧ priest) ∨ (¬teruma ∧ levite))

theorem uniqueSelection (priest : Prop) (levite : Prop) (teruma : Prop) : ¬(priest ∧ levite) → suitable Person.akiva priest levite teruma → (teruma ↔ priest) ∧ (¬teruma ↔ levite) := by
  unfold suitable at *
  grind

theorem switchingGifts (priest : Prop) (levite : Prop) : ¬(suitable Person.akiva priest levite True ↔ suitable Person.akiva priest levite False) ↔ (priest ↔ ¬levite) := by
  unfold suitable at *
  grind

end Talmud.DistinctRecipients
