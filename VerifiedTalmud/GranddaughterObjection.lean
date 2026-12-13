import VerifiedTalmud.Catalog

namespace Talmud.GranddaughterObjection
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:11.
MODELING: Two opposing answers occur without individual assignment to Hanania and Mana. Test the challenge from the comparative case, taking extension of its eligibility as a further premise. -/

def argument (qualifies : Prop) (comparison : Prop) (transfers : Prop) := comparison ∧ transfers → qualifies

def adverse (qualifies : Prop) := ¬qualifies

theorem costOfAdverseAnswer (qualifies : Prop) (comparison : Prop) (transfers : Prop) : adverse qualifies → (argument qualifies comparison transfers ↔ ¬comparison ∨ ¬transfers) := by
  unfold argument adverse at *
  grind

theorem whenEvidenceDecides (comparison : Prop) (transfers : Prop) : comparison → (argument True comparison transfers ∧ argument False comparison transfers ↔ ¬transfers) := by
  unfold argument at *
  grind

end Talmud.GranddaughterObjection
