import VerifiedTalmud.Catalog

namespace Talmud.SevenPeoplesAllocation
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:4:13.
MODELING: Compare Eleazar's seven loci with Abun's seven peoples under a proposed assignment of one people per locus. Count duplicates as assignments beyond the first for each represented people. -/

def loci (p : Person) (places : Nat) := p=«rabbi-elazar-b-pedat» ∧ places=7

def targets (p : Person) (peoples : Nat) := p=«rabbi-abun-jerusalem» ∧ peoples=7

def cover (places : Nat) (peoples : Nat) (missing : Nat) (duplicates : Nat) := missing≤peoples ∧ places=peoples-missing+duplicates

theorem costOfRepetition (places : Nat) (peoples : Nat) (missing : Nat) (duplicates : Nat) : loci «rabbi-elazar-b-pedat» places → targets «rabbi-abun-jerusalem» peoples → cover places peoples missing duplicates → duplicates=missing := by
  unfold loci targets cover at *
  grind

theorem exampleOfUndercoverage (places : Nat) (peoples : Nat) : loci «rabbi-elazar-b-pedat» places → targets «rabbi-abun-jerusalem» peoples → cover places peoples 1 1 ∧ cover places peoples 0 0 := by
  unfold loci targets cover at *
  grind

end Talmud.SevenPeoplesAllocation
