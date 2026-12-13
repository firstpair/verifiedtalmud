import VerifiedTalmud.Catalog

namespace Talmud.DoubledVerseAllocation
open Catalog

/- SOURCE: Sotah 28a:7–12.
MODELING: Count distinct exegetical uses in each of three functions, not physical verses. Akiva's additional readings of the prefixes supply one more use per function than Rabbi's base allocation. -/

def doubleUse (p : Person) (instruction : Nat) (action : Nat) (knowledge : Nat) (total : Nat) := p=Person.akiva ∧ instruction=2 ∧ action=2 ∧ knowledge=2 ∧ total=instruction+action+knowledge

def singleUse (p : Person) (instruction : Nat) (action : Nat) (knowledge : Nat) (total : Nat) := p=rabi ∧ instruction=1 ∧ action=1 ∧ knowledge=1 ∧ total=instruction+action+knowledge

theorem pairedBudgets (instruction : Nat) (action : Nat) (knowledge : Nat) (total : Nat) : doubleUse Person.akiva instruction action knowledge total → ∀ c a k t, singleUse rabi c a k t → total=2*t ∧ total-t=3 := by
  unfold doubleUse singleUse at *
  grind

theorem noSparePair (instruction : Nat) (action : Nat) (knowledge : Nat) (total : Nat) : singleUse rabi instruction action knowledge total → ∀ c a, 2≤c → 2≤a → total<c+a := by
  unfold singleUse at *
  grind

end Talmud.DoubledVerseAllocation
