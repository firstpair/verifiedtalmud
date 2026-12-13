import VerifiedTalmud.Catalog

namespace Talmud.EqualHearing
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:6–7.
MODELING: Distinguish the rejected social equality inference and the equal treatment conditions transmitted by Rabbi Yose son of Rabbi Abun and Rabbi Huna. Each procedural variable denotes parity. -/

def hearing (p : Person) (posture : Prop) (speech : Prop) (face : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ posture ∧ speech ∧ face

theorem mixedRanks (sameRank : Prop) (posture : Prop) (speech : Prop) (face : Prop) : posture → speech → ¬sameRank → (¬(hearing «rebbi-yose-b-rebbu-abun» posture speech face ↔ sameRank) ↔ face) := by
  unfold hearing at *
  grind

theorem socialParityInsufficient (sameRank : Prop) (posture : Prop) (speech : Prop) (face : Prop) : sameRank → face → (¬hearing «rebbi-yose-b-rebbu-abun» posture speech face ↔ ¬posture ∨ ¬speech) := by
  unfold hearing at *
  grind

end Talmud.EqualHearing
