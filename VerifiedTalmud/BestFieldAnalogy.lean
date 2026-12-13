import VerifiedTalmud.Catalog

namespace Talmud.BestFieldAnalogy
open Catalog

/- SOURCE: Bava Kamma 59a:4–6.
MODELING: Abaye’s proposed equivalence of valuation standards. Represent the surviving crop benchmark and injured party’s best field on one scale. Hold the separate choice of assets apart. -/

def proposal (p : Person) (remainder : Nat) (victim : Nat) := p=abaye ∧ remainder=victim

def sameAward (p : Person) (remainder : Nat) (best : Nat) := p=«rabbi-yose-hagelili» ∧ best=remainder

theorem transferAppraisal (remainder : Nat) (victim : Nat) (best : Nat) : proposal abaye remainder victim → (sameAward «rabbi-yose-hagelili» remainder best ↔ best=victim) := by
  unfold proposal sameAward at *
  grind

theorem necessaryBridge (remainder : Nat) (victim : Nat) (best : Nat) : sameAward «rabbi-yose-hagelili» remainder best → (¬proposal abaye remainder victim ↔ best≠victim) := by
  unfold proposal sameAward at *
  grind

end Talmud.BestFieldAnalogy
