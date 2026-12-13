import VerifiedTalmud.Catalog

namespace Talmud.DistributedSigns
open Catalog

/- SOURCE: Niddah 52b:3–4.
MODELING: Restrict to a pair of sites. Compare Shmuel's distributed evidence with the single-site condition Rav Hisda reports for the sages. -/

def combined (p : Person) (first : Nat) (second : Nat) := p=«shmuel-(amora)» ∧ 2≤first+second

def single (p : Person) (first : Nat) (second : Nat) := p=«rav-chisda» ∧ (2≤first ∨ 2≤second)

theorem uniqueSeparation (first : Nat) (second : Nat) : ¬(combined «shmuel-(amora)» first second ↔ single «rav-chisda» first second) ↔ first=1 ∧ second=1 := by
  unfold combined single at *
  grind

theorem threeSigns (first : Nat) (second : Nat) : 3≤first+second → single «rav-chisda» first second ∧ combined «shmuel-(amora)» first second := by
  unfold combined single at *
  grind

end Talmud.DistributedSigns
