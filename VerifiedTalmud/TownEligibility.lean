import VerifiedTalmud.Catalog

namespace Talmud.TownEligibility
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 1:4:1.
MODELING: Combine town membership with a suitability filter for the town project. Interpret Rabban Shimon ben Gamliel as the second in the Mishnah. Hold other conditions fixed. No test for suitability itself is offered. -/

def resident (months : Nat) (bought : Prop) := 12 ≤ months ∨ bought
def assessed (p : Person) (months : Nat) (bought apt : Prop) :=
  resident months bought ∧ (p = «rabban-shimon-b-gamliel-(ii)» → apt)

theorem purchase (n : Nat) (a : Prop) :
    (assessed «rabban-shimon-b-gamliel-(ii)» n True a ∧
      ¬assessed «rabban-shimon-b-gamliel-(ii)» n False a) ↔ n < 12 ∧ a := by
  unfold assessed resident
  grind

theorem elapsed (n k : Nat) (a b : Prop) :
    (¬assessed «rabban-shimon-b-gamliel-(ii)» n b a ∧
      assessed «rabban-shimon-b-gamliel-(ii)» (n+k) b a)
    ↔ a ∧ ¬b ∧ n < 12 ∧ 12-n ≤ k := by
  unfold assessed resident
  grind

theorem separation (n : Nat) (b : Prop) :
    (∀ a, assessed «rabban-shimon-b-gamliel-(ii)» n b a ↔ a) ↔ resident n b := by
  constructor
  · exact fun h => ((h True).mpr trivial).1
  · unfold assessed
    grind

end Talmud.TownEligibility
