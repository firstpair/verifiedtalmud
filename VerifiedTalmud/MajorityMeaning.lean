import VerifiedTalmud.Catalog

namespace Talmud.MajorityMeaning
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:5:4.
MODELING: Apply strict majority to the measure in Samuel’s report. No assumption on the absolute size of a needle width. -/

def major (p : Person) (portion : Nat) (total : Nat) := p=«shmuel-(amora)» ∧ portion≤total ∧ total<2*portion

theorem equalHalves (portion : Nat) (total : Nat) : portion≤total → (major «shmuel-(amora)» portion total ↔ total-portion<portion) := by
  unfold major at *
  grind

theorem firstMajority (portion : Nat) (total : Nat) : portion<total → (¬major «shmuel-(amora)» portion total ∧ major «shmuel-(amora)» (portion+1) total ↔ total=2*portion ∨ total=2*portion+1) := by
  unfold major at *
  grind

end Talmud.MajorityMeaning
