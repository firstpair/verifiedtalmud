import VerifiedTalmud.Catalog

namespace Talmud.PrayerCorrespondences
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:3:7–8.
MODELING: Count blessings over recitations of the two forms in Yudan Antordiyya's and Abba of Carthage's correspondences. Hold other prayers outside the sum. -/

def sabbath (p : Person) (sabbaths : Nat) (satCount : Nat) := p=«rebbi-yudan-antordiyya» ∧ satCount=7*sabbaths

def festival (p : Person) (newYears : Nat) (festCount : Nat) := p=«rebbi-abba-from-carthage» ∧ festCount=9*newYears

def combined (satCount : Nat) (festCount : Nat) (total : Nat) := total=satCount+festCount

theorem recoveringExcess (sabbaths : Nat) (newYears : Nat) (satCount : Nat) (festCount : Nat) (total : Nat) : sabbath «rebbi-yudan-antordiyya» sabbaths satCount → festival «rebbi-abba-from-carthage» newYears festCount → combined satCount festCount total → total-7*(sabbaths+newYears)=2*newYears := by
  unfold sabbath festival combined at *
  grind

theorem uniqueReconstruction (sabbaths : Nat) (newYears satCount festCount total x y : Nat) : sabbath «rebbi-yudan-antordiyya» sabbaths satCount → festival «rebbi-abba-from-carthage» newYears festCount → combined satCount festCount total → total=7*x+9*y → sabbaths+newYears=x+y → sabbaths=x ∧ newYears=y := by
  unfold sabbath festival combined at *
  grind

end Talmud.PrayerCorrespondences
