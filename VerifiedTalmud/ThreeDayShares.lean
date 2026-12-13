import VerifiedTalmud.Catalog

namespace Talmud.ThreeDayShares
open Catalog

/- SOURCE: Bava Batra 13a:2–3.
MODELING: Use Rav Nahman’s allocation for an indivisible inherited animal across complete cycles only. The ordinary heir gets one day and the firstborn two for each cycle. -/

def rotation (p : Person) (ordinary elder total : Nat) := p=«rav-nachman-b-yaakov» ∧ elder=2*ordinary ∧ total=ordinary+elder

theorem recover (a b t : Nat) (h : rotation «rav-nachman-b-yaakov» a b t) : t/3=a ∧ t%3=0 := by
  simp [rotation] at h; omega

theorem appendDays (a b t x y : Nat) (h : rotation «rav-nachman-b-yaakov» a b t) : rotation «rav-nachman-b-yaakov» (a+x) (b+y) (t+x+y) ↔ y=2*x := by
  unfold rotation at *
  grind

end Talmud.ThreeDayShares
