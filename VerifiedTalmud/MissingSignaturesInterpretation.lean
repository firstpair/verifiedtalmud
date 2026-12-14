import VerifiedTalmud.Catalog

namespace Talmud.MissingSignaturesInterpretation
open Catalog

/- SOURCE: Gittin 81b:13.
MODELING: Model the all-sign decree by a simple count of distinct designated witnesses, assuming no outsider signs. Compare with a two-signature minimum only. -/

def allRule (invited : Nat) (signed : Nat) := signed=invited

def pair (signed : Nat) := 2≤signed

theorem shortfall (invited : Nat) (signed : Nat) : signed≤invited → (pair signed ∧ ¬allRule invited signed ↔ 2≤signed ∧ signed<invited) := by
  unfold allRule pair at *
  grind

theorem firstDifference (invited : Nat) (signed : Nat) : signed≤invited → invited≤2 → pair signed → allRule invited signed := by
  unfold allRule pair at *
  grind

end Talmud.MissingSignaturesInterpretation
