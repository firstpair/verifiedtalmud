import VerifiedTalmud.Catalog

namespace Talmud.MixedOfferingsCount
open Catalog

/- SOURCE: Zevachim 75a:1.
MODELING: Abaye cites four placements per item as the initial standard, and one per item or four collectively as sufficient examples. Compare their counts for a positive group without assuming equal distribution. -/

def initial (p : Person) (count : Nat) (total : Nat) := p=abaye ∧ count>0 ∧ total=4*count

def individual (count : Nat) (total : Nat) := count>0 ∧ total=count

def combined (total : Nat) := total=4

theorem whenTheFallbackCountsCoincide (count : Nat) (total : Nat) : individual count total → combined total → count=4 ∧ ¬initial abaye count total := by
  unfold initial individual combined at *
  grind

theorem bothReductionsAreStrict (count : Nat) (total : Nat) : initial abaye count total → 1<count → count<total ∧ 4<total := by
  unfold initial at *
  grind

end Talmud.MixedOfferingsCount
