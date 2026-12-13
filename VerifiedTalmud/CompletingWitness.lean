import VerifiedTalmud.Catalog

namespace Talmud.CompletingWitness
open Catalog

/- SOURCE: Gittin 81b:24.
MODELING: Test the reading corrected by Pappa against the cited relative case. Use a sufficient relative case and a necessary validity condition, not general testimony law. -/

def version (relative : Prop) (accepted : Prop) := relative → accepted

def revision (p : Person) (valid : Prop) (accepted : Prop) := p=«rav-pappa» ∧ (accepted → valid)

theorem disputedRelative (relative : Prop) (valid : Prop) (accepted : Prop) : version relative accepted → revision «rav-pappa» valid accepted → relative → valid := by
  unfold version revision at *
  grind

theorem conflictPattern (relative : Prop) (valid : Prop) (accepted : Prop) : relative → ¬valid → (revision «rav-pappa» valid accepted ↔ ¬version relative accepted) := by
  unfold version revision at *
  grind

end Talmud.CompletingWitness
