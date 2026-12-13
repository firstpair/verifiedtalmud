import VerifiedTalmud.Catalog

namespace Talmud.AmbassadorOrder
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:1:5.
MODELING: Analyze Shmuel's ranking analogy. Larger values indicate higher rank. Preserve the weak claim that the first envoy does not outrank the other king. -/

def ranking (p : Person) (highKing : Nat) (lowKing : Nat) (highEnvoy : Nat) (lowEnvoy : Nat) := p=«shmuel-(amora)» ∧ highKing>lowKing ∧ highEnvoy>lowEnvoy ∧ highEnvoy≤lowKing

theorem outerSeparation (highKing : Nat) (lowKing : Nat) (highEnvoy : Nat) (lowEnvoy : Nat) : ranking «shmuel-(amora)» highKing lowKing highEnvoy lowEnvoy → highKing≥lowEnvoy+2 := by
  unfold ranking at *
  grind

theorem tiedMiddle (highKing : Nat) (lowKing : Nat) (highEnvoy : Nat) (lowEnvoy : Nat) : ranking «shmuel-(amora)» highKing lowKing highEnvoy lowEnvoy → highKing=lowEnvoy+2 → highEnvoy=lowKing ∧ lowKing=lowEnvoy+1 := by
  unfold ranking at *
  grind

end Talmud.AmbassadorOrder
