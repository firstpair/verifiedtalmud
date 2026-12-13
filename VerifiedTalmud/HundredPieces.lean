import VerifiedTalmud.Catalog

namespace Talmud.HundredPieces
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:10.
MODELING: For Yehuda's example count a single sacred piece among a hundred ordinary pieces. Compare the literal two-hundred citation as a numerical test only, without transferring the rule from living animals. -/

def mixture (p : Person) (pieces : Nat) (sacred : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ sacred=1 ∧ pieces=100 ∧ total=pieces+sacred

theorem differentCounts (pieces : Nat) (sacred : Nat) (total : Nat) : mixture «rabbi-yehudah-b-ilai» pieces sacred total → pieces<200 ∧ total=101 ∧ total<200 := by
  unfold mixture at *
  grind

theorem differentShortfalls (pieces : Nat) (sacred : Nat) (total : Nat) : mixture «rabbi-yehudah-b-ilai» pieces sacred total → ∀ n, total+n=200 → pieces+n=199 := by
  unfold mixture at *
  grind

end Talmud.HundredPieces
