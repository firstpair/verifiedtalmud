import VerifiedTalmud.Catalog

namespace Talmud.SandalReadings
open Catalog

/- SOURCE: Yevamot 102b:2–4.
MODELING: Compare two readings of Rav when removal is or is not witnessed. Intent means established joint intent. Disqualification for the brothers and release to outsiders are separate consequences in this restricted evidential model. -/

def bars (p : Person) (second seen intent : Prop) := p=rav ∧ seen ∧ (second ∨ intent)
def releases (seen intent : Prop) := seen ∧ intent

theorem middle (s w i : Prop) : (bars rav s w i ∧ ¬releases w i) ↔ s ∧ w ∧ ¬i := by
  unfold bars releases
  grind

theorem common (w i : Prop) : (∀ s : Prop, bars rav s w i) ↔ releases w i := by
  constructor
  · intro h; specialize h False; unfold bars at h; unfold releases; grind
  · unfold bars releases; grind

end Talmud.SandalReadings
