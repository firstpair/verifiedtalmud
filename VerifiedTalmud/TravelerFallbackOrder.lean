import VerifiedTalmud.Catalog

namespace Talmud.TravelerFallbackOrder
open Catalog

/- SOURCE: Shabbat 153a:15–16.
MODELING: For the available options compare the non-Jewish companion, donkey and remaining human alternatives as ordered groups. No resolution of the following tie is assumed. -/

def first (companion : Prop) := companion

def second (companion : Prop) (donkey : Prop) := ¬companion ∧ donkey

def third (companion : Prop) (donkey : Prop) (other : Prop) := ¬companion ∧ ¬donkey ∧ other

theorem exhaustion (companion : Prop) (donkey : Prop) (other : Prop) : (first companion ∨ second companion donkey ∨ third companion donkey other) ↔ companion ∨ donkey ∨ other := by
  unfold first second third at *
  grind

theorem earlierAlternative (companion : Prop) (other : Prop) : third companion False other ∧ second companion True ↔ ¬companion ∧ other := by
  unfold second third at *
  grind

end Talmud.TravelerFallbackOrder
