import VerifiedTalmud.Catalog

namespace Talmud.TalentReckoning
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:4:10.
MODELING: Read Yohanan ben Zakkai's defense of Moses with the double talent and the challenger's sixty-pound standard. Missing means the apparent gap from using one ordinary unit for one sacred unit. -/

def scale (p : Person) (ordinary : Nat) (sacred : Nat) (missing : Nat) := p=«rabban-yochanan-b-zakkai» ∧ sacred=2*ordinary ∧ ordinary+missing=sacred

theorem apparentHalf (ordinary : Nat) (sacred : Nat) (missing : Nat) : scale «rabban-yochanan-b-zakkai» ordinary sacred missing → 2*missing=sacred := by
  unfold scale at *
  grind

theorem twoRemainders (ordinary : Nat) (sacred : Nat) (missing : Nat) : scale «rabban-yochanan-b-zakkai» ordinary sacred missing → ordinary=60 → ordinary<71 ∧ 71<sacred ∧ ordinary<96 ∧ 96<sacred := by
  unfold scale at *
  grind

end Talmud.TalentReckoning
