import VerifiedTalmud.Catalog

namespace Talmud.TwoQueriesOneReply
open Catalog

/- SOURCE: Yoma 73a:19.
MODELING: Model David's example in the objection using spoken order. The continuation is outside the cited unit, so the second question's apparent priority is not resolved here. -/

def limitRule (firstHeard : Prop) (secondHeard : Prop) := ¬(firstHeard ∧ secondHeard)

def order (firstHeard : Prop) (secondHeard : Prop) := secondHeard → firstHeard

def exampleCase (p : Person) (secondHeard : Prop) := p=«king-david» ∧ secondHeard

theorem singleAnswerCreatesDifficulty (firstHeard : Prop) (secondHeard : Prop) : exampleCase «king-david» secondHeard → limitRule firstHeard secondHeard → ¬firstHeard ∧ ¬order firstHeard secondHeard := by
  unfold limitRule order exampleCase at *
  grind

theorem relabelingAsAPossibleRepair (firstHeard : Prop) (secondHeard : Prop) : exampleCase «king-david» secondHeard → limitRule firstHeard secondHeard → limitRule secondHeard firstHeard ∧ order secondHeard firstHeard := by
  unfold limitRule order exampleCase at *
  grind

end Talmud.TwoQueriesOneReply
