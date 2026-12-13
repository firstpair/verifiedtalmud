import VerifiedTalmud.Catalog

namespace Talmud.ReversedKonamAttribution
open Catalog

/- SOURCE: Shevuot 22b:2.
MODELING: Use the explicitly reversed version for personal vows. Count comparable otherwise qualifying uses by the vower and another person, one assessment per separate occasion. -/

def meir (p : Person) (total : Nat) := p=«rabbi-meir» ∧ total=0

def sages (selfCases : Nat) (friendCases : Nat) (total : Nat) := total=selfCases ∧ total≤selfCases+friendCases

theorem whereTotalsDiffer (selfCases : Nat) (friendCases : Nat) (total : Nat) : sages selfCases friendCases total → (meir «rabbi-meir» total ↔ selfCases=0) := by
  unfold meir sages at *
  grind

theorem scopeOfTheDispute (selfCases : Nat) (friendCases : Nat) (total : Nat) : sages selfCases friendCases total → (total=selfCases+friendCases ↔ friendCases=0) := by
  unfold sages at *
  grind

end Talmud.ReversedKonamAttribution
