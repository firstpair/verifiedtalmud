import VerifiedTalmud.Catalog

namespace Talmud.DividedStandingGrain
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:4:3.
MODELING: Use equal grain units and apply the two ownership rulings only after actual partition. Liable counts grain subject to the obligation, not the gift itself. -/

def divided (whole : Nat) (jewishShare : Nat) (otherShare : Nat) (liable : Nat) := whole=jewishShare+otherShare ∧ liable=jewishShare

theorem extentOfExemption (whole : Nat) (jewishShare : Nat) (otherShare : Nat) (liable : Nat) : divided whole jewishShare otherShare liable → whole-liable=otherShare ∧ (whole=liable ↔ otherShare=0) := by
  unfold divided at *
  grind

theorem reallocation (whole : Nat) (jewishShare : Nat) (otherShare : Nat) (liable : Nat) : divided whole jewishShare otherShare liable → ∀ j o l, divided whole j o l → liable≤l → otherShare-o=l-liable := by
  unfold divided at *
  grind

end Talmud.DividedStandingGrain
