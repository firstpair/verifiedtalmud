import VerifiedTalmud.Catalog

namespace Talmud.CarcassExceptionScope
open Catalog

/- SOURCE: Pesachim 23b:1–2.
MODELING: Use the second explanation in which both begin with a broad ban. A separate permit for benefit from fat is needed only for an uncovered part. -/

def galilean (p : Person) (wideBan : Prop) (includesParts : Prop) := p=«rabbi-yose-hagelili» ∧ wideBan ∧ ¬includesParts

def akiva (p : Person) (wideBan : Prop) (includesParts : Prop) := p=Person.akiva ∧ wideBan ∧ includesParts

def gap (wideBan : Prop) (includesParts : Prop) (needsPermit : Prop) := needsPermit ↔ wideBan ∧ ¬includesParts

theorem extraVerseAsEvidence (wideBan : Prop) (includesParts : Prop) (needsPermit : Prop) : wideBan → gap wideBan includesParts needsPermit → (needsPermit ↔ galilean «rabbi-yose-hagelili» wideBan includesParts ∧ ¬akiva Person.akiva wideBan includesParts) := by
  unfold galilean akiva gap at *
  grind

theorem exhaustiveAlternative (wideBan : Prop) (includesParts : Prop) (needsPermit : Prop) : wideBan → gap wideBan includesParts needsPermit → (¬needsPermit ↔ akiva Person.akiva wideBan includesParts ∧ ¬galilean «rabbi-yose-hagelili» wideBan includesParts) := by
  unfold galilean akiva gap at *
  grind

end Talmud.CarcassExceptionScope
