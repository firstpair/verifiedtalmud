import VerifiedTalmud.Catalog

namespace Talmud.AirspaceStrictness
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:1:1–2.
MODELING: Count independent cases of the three trajectories in the Mishnah. The first two end in the opposite domain. The third crosses public space between private domains. Counts measure cases classified liable, with no assertion about the number of offerings. -/

def casesLiable (p : Option Person) (outward inward across : Nat) :=
  outward + inward + if p=some Person.akiva then across else 0

theorem difference (x y z : Nat) :
    casesLiable (some Person.akiva) x y z - casesLiable none x y z = z := by
  simp [casesLiable]

theorem thresholds (x y z n : Nat) :
    (casesLiable none x y z ≤ n ∧ n < casesLiable (some Person.akiva) x y z) ↔
      x+y ≤ n ∧ n-(x+y)<z := by
  simp [casesLiable]
  omega

theorem observational (a b c d e f : Nat) :
    (casesLiable none a b c = casesLiable none d e f ∧
    casesLiable (some Person.akiva) a b c = casesLiable (some Person.akiva) d e f) ↔
      a+b=d+e ∧ c=f := by
  simp [casesLiable]
  omega

end Talmud.AirspaceStrictness
