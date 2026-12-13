import VerifiedTalmud.Catalog

namespace Talmud.RitualScopeCollision
open Catalog

/- SOURCE: Pesachim 84b:17–18.
MODELING: The juxtaposed formulations may be separate qualifications. Test combining the altar exclusion with an unrestricted reading of the eating-time test. No assertion that they share a speaker. -/

def excluded (altar : Prop) (applies : Prop) := altar → ¬applies

def timed (timeToEat : Prop) (applies : Prop) := applies ↔ timeToEat

theorem necessaryDomainLimit (altar : Prop) (timeToEat : Prop) (applies : Prop) : excluded altar applies → timed timeToEat applies → ¬(altar ∧ timeToEat) := by
  unfold excluded timed at *
  grind

theorem conditionalCombination (altar : Prop) (timeToEat : Prop) (applies : Prop) : (applies ↔ ¬altar ∧ timeToEat) → excluded altar applies ∧ (¬altar → timed timeToEat applies) := by
  unfold excluded timed at *
  grind

end Talmud.RitualScopeCollision
