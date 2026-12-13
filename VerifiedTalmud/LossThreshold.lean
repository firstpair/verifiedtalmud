import VerifiedTalmud.Catalog

namespace Talmud.LossThreshold
open Catalog

/- SOURCE: Pesachim 20b:17.
MODELING: Model Abaye's distinction by an unknown integral concern threshold. Loss of the wood is treated as minor and the contrasted loss as major. -/

def classification (p : Person) (small : Nat) (large : Nat) (cutoff : Nat) := p=abaye ∧ small<cutoff ∧ cutoff≤large

theorem separationPossible (small : Nat) (large : Nat) : (∃ c : Nat, classification abaye small large c) ↔ small<large := by
  unfold classification
  constructor
  · grind
  · intro h
    exact ⟨large,by grind⟩

theorem uniqueThreshold (small : Nat) (large : Nat) (cutoff : Nat) : classification abaye small large cutoff → large=small+1 → cutoff=large ∧ ∀ c : Nat, classification abaye small large c → c=cutoff := by
  unfold classification at *
  grind

end Talmud.LossThreshold
