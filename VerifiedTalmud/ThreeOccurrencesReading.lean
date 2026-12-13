import VerifiedTalmud.Catalog

namespace Talmud.ThreeOccurrencesReading
open Catalog

/- SOURCE: Yevamot 64b:13.
MODELING: Rava’s passage with its threefold qualification. Compare two distinct patterns counted separately with a proposed pooled threshold. A textual comparison only. -/

def separate (p : Person) (first : Nat) (second : Nat) := p=rava ∧ (3≤first ∨ 3≤second)

def pooled (first : Nat) (second : Nat) := 3≤first+second

theorem poolingError (first : Nat) (second : Nat) : pooled first second ∧ ¬separate rava first second ↔ first+second≥3 ∧ first>0 ∧ second>0 ∧ first≤2 ∧ second≤2 := by
  unfold separate pooled at *
  grind

theorem independentIncrease (first : Nat) (second : Nat) (extra : Nat) : ¬separate rava first second → (separate rava (first+extra) second ↔ 3-first≤extra) := by
  unfold separate at *
  grind

end Talmud.ThreeOccurrencesReading
