import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulBranches
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:7:4.
MODELING: Abstract the argument by cases attributed to Yose ben Abun. Ordinary and unused denote support for permission on the two branches. Treat the second as disputed. No practical ruling. -/

def test (p : Person) (ordinary : Prop) (unused : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ ordinary ∧ unused

theorem disputedPremise (ordinary : Prop) (unused : Prop) : ordinary → (test «rebbi-yose-b-rebbu-abun» ordinary unused ↔ unused) := by
  unfold test at *
  grind

theorem partialChallenge (unused : Prop) : ¬unused → ¬test «rebbi-yose-b-rebbu-abun» True unused ∧ ¬test «rebbi-yose-b-rebbu-abun» False unused := by
  unfold test at *
  grind

end Talmud.DoubtfulBranches
