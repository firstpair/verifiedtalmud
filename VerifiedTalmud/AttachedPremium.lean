import VerifiedTalmud.Catalog

namespace Talmud.AttachedPremium
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:4:1.
MODELING: Compare the reinvestment requirement for attached produce only. Assume the appraisal with fruit is at least the bare appraisal. Ignore subsequent income. -/

def capital (p : Option Person) (full bare : Nat) := if p=some «rabbi-meir» then full-bare else 0

theorem invariant (a b n : Nat) : capital (some «rabbi-meir») (a+n) (b+n) = capital (some «rabbi-meir») a b := by
  simp [capital]; omega

theorem additive (a b c d : Nat) (h : b≤a) (k : d≤c) : capital (some «rabbi-meir») a b + capital (some «rabbi-meir») c d = capital (some «rabbi-meir») (a+c) (b+d) := by
  simp [capital] <;> omega

end Talmud.AttachedPremium
