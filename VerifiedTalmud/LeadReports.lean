import VerifiedTalmud.Catalog

namespace Talmud.LeadReports
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:3:3.
MODELING: Encode the two inversions transmitted in Shmuel’s name. Leave the allocation in the paired report open despite the earlier separate report. -/

def reading (p : Person) (hand neck : Prop) := p=«shmuel-(amora)» ∧ (hand ↔ ¬neck)

theorem recover (a b c d : Prop) (h : reading «shmuel-(amora)» a b) (k : reading «shmuel-(amora)» c d) : (a ↔ c) ↔ (b ↔ d) := by
  unfold reading at *
  grind

theorem flip (a b : Prop) : reading «shmuel-(amora)» (¬a) (¬b) ↔ reading «shmuel-(amora)» a b := by
  unfold reading at *
  grind

end Talmud.LeadReports
