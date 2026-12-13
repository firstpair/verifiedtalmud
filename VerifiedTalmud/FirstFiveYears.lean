import VerifiedTalmud.Catalog

namespace Talmud.FirstFiveYears
open Catalog

/- SOURCE: Bava Metzia 67b:3–5.
MODELING: Compare the two fixed-term arrangements, counting completed years. The later years receive full valuation. Deducted counts earlier years receiving an initial deduction. Leave the two sages unassigned. -/

def schedule (years : Nat) (full : Nat) := full=years-5

def firstCase (deducted : Nat) := deducted=0

def secondCase (years : Nat) (deducted : Nat) (full : Nat) := deducted=years-full

theorem uncreditedInterval (years : Nat) (deducted : Nat) (full : Nat) : schedule years full → firstCase deducted → years-full-deducted=min years 5 := by
  unfold schedule firstCase at *
  omega

theorem differenceBetweenVersions (years : Nat) (deducted : Nat) (full : Nat) : schedule years full → (firstCase deducted ∧ secondCase years deducted full ↔ years=0 ∧ deducted=0) := by
  unfold schedule firstCase secondCase at *
  grind

end Talmud.FirstFiveYears
