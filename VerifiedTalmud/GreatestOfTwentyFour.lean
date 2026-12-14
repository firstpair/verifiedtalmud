import VerifiedTalmud.Catalog

namespace Talmud.GreatestOfTwentyFour
open Catalog

/- SOURCE: Ketubot 77b:3.
MODELING: Model the elder’s comparison reported by Yosei as a unique strict maximum among twenty-four categories. Equal includes the highlighted category. This is an ordinal reconstruction only. -/

def rank (p : Person) (lesser : Nat) (equal : Nat) (greater : Nat) := p=«rabbi-yose-b-chalafta» ∧ lesser+equal+greater=24 ∧ equal=1 ∧ greater=0

theorem strictPredecessors (lesser : Nat) (equal : Nat) (greater : Nat) : rank «rabbi-yose-b-chalafta» lesser equal greater → lesser=23 ∧ equal<lesser := by
  unfold rank at *
  grind

theorem tieObstruction (lesser : Nat) (equal : Nat) (greater : Nat) : lesser+equal+greater=24 → 2≤equal → lesser<23 ∧ ¬rank «rabbi-yose-b-chalafta» lesser equal greater := by
  unfold rank at *
  grind

end Talmud.GreatestOfTwentyFour
