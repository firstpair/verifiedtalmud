import VerifiedTalmud.Catalog

namespace Talmud.CycleTransfer
open Catalog

/- SOURCE: Niddah 63b:6–8.
MODELING: Use the three consecutive shifts to day twenty in the tradition recalled by Abaye. Contrast the sages’ day test reconstructed as two occurrences. These are attributed textual counts only. -/

def third (p : Person) (count : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ count≥3

def second (count : Nat) := count≥2

def old (count : Nat) := count<3

theorem intermediateCase (count : Nat) : second count ∧ old count ↔ count=2 := by
  unfold second old at *
  grind

theorem transitionWitness (count : Nat) : ¬third «rabban-shimon-b-gamliel-(ii)» count ∧ third «rabban-shimon-b-gamliel-(ii)» (count+1) ↔ count=2 ∧ second count := by
  unfold third second at *
  grind

end Talmud.CycleTransfer
