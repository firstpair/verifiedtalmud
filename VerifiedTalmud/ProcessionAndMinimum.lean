import VerifiedTalmud.Catalog

namespace Talmud.ProcessionAndMinimum
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:4:5–6.
MODELING: Compare the ram's stated sufficient three with eleven, and the private bull's three pairs with the public twenty-four. Use the private figure as a comparison baseline, not a universal minimum. -/

def counts (ramMinimum : Nat) (ramPublic : Nat) (bullPrivate : Nat) (bullPublic : Nat) := ramMinimum=3 ∧ ramPublic=11 ∧ bullPrivate=2+2+2 ∧ bullPublic=24

theorem unequalAdditions (ramMinimum : Nat) (ramPublic : Nat) (bullPrivate : Nat) (bullPublic : Nat) : counts ramMinimum ramPublic bullPrivate bullPublic → bullPublic-bullPrivate=(ramPublic-ramMinimum)+10 := by
  unfold counts at *
  grind

theorem noCommonMultiplier (ramMinimum : Nat) (ramPublic : Nat) (bullPrivate : Nat) (bullPublic : Nat) : counts ramMinimum ramPublic bullPrivate bullPublic → 4*bullPrivate=bullPublic ∧ 4*ramMinimum=ramPublic+1 := by
  unfold counts at *
  grind

end Talmud.ProcessionAndMinimum
