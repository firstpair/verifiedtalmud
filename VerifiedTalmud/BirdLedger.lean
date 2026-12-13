import VerifiedTalmud.Catalog

namespace Talmud.BirdLedger
open Catalog

/- SOURCE: Zevachim 68a:3–5.
MODELING: In the forgotten designation case, compare the anonymous four plus two plus one with Ben Azzai's two final offerings. Add disjoint repetitions of the case. -/

def birdLedger (p : Person) (cases : Nat) (total : Nat) := p=«shimon-b-azzai» ∧ (total=4*cases+2*cases+2*cases)

theorem criterion (cases : Nat) (total : Nat) (h : birdLedger «shimon-b-azzai» cases total) : total-7*cases=cases := by
  unfold birdLedger at *
  grind

theorem consequence (cases : Nat) (total : Nat) (h : birdLedger «shimon-b-azzai» cases total) : total-cases=7*cases := by
  unfold birdLedger at *
  grind

end Talmud.BirdLedger
