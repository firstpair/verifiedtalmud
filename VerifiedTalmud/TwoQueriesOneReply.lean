import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoQueriesOneReply
open Catalog

/- SOURCE: Yoma 73a:19.
MODELING: Model David's example in the objection using spoken order. The continuation is outside the cited unit, so the second question's apparent priority is not resolved here. -/

def limitRule (firstHeard : Prop) (secondHeard : Prop) := ¬(firstHeard ∧ secondHeard)

def order (firstHeard : Prop) (secondHeard : Prop) := secondHeard → firstHeard

def exampleCase (p : Person) (secondHeard : Prop) := p=«king-david» ∧ secondHeard

def attribution19 : List String := ["אין", "שואלין", "שני", "דברים", "כאחד", "ואם", "שאל", "אין", "מחזירין", "אלא", "אחד", "ואין", "מחזירין", "לו", "אלא", "ראשון", "שנאמר", "(שמואל", "א", "כג,", "יא)", "היסגירוני", "בעלי", "קעילה", "בידו", "הירד", "שאול", "וגו'", "ויאמר", "ה'", "ירד", "והא", "אמרת", "אין", "מחזירין", "אלא", "ראשון", "דוד", "שאל"]

def participant (p : Person) : Bool :=
  if p = «king-saul» then decide ((attribution19.drop 26).take 1 = ["שאול"]) else
  false

theorem singleAnswerCreatesDifficulty (firstHeard : Prop) (secondHeard : Prop) : (participant «king-saul» = true) ∧
    (exampleCase «king-david» secondHeard → limitRule firstHeard secondHeard → ¬firstHeard ∧ ¬order firstHeard secondHeard) := by
  refine ⟨by decide, ?_⟩
  unfold limitRule order exampleCase at *
  grind

theorem relabelingAsAPossibleRepair (firstHeard : Prop) (secondHeard : Prop) : (participant «king-saul» = true) ∧
    (exampleCase «king-david» secondHeard → limitRule firstHeard secondHeard → limitRule secondHeard firstHeard ∧ order secondHeard firstHeard) := by
  refine ⟨by decide, ?_⟩
  unfold limitRule order exampleCase at *
  grind

end Talmud.TwoQueriesOneReply
