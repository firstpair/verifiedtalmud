import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DistinctCourtOaths
open Catalog

/- SOURCE: Bava Kamma 106a:7–9.
MODELING: Distinguish venue from timing in Rav Nahman's reconstruction of Rav. This is an explanation of another's ruling, not his own endorsement. An early oath precedes the court's requirement. -/

def fullFirst (firstCourt : Prop) (firstEarly : Prop) := firstCourt ∧ ¬firstEarly

def fullLast (lastCourt : Prop) (lastEarly : Prop) := lastCourt ∧ ¬lastEarly

def answer (p : Person) (firstCourt : Prop) (lastCourt : Prop) (firstEarly : Prop) (lastEarly : Prop) := p=«rav-nachman-b-yaakov» ∧ firstCourt ∧ lastCourt ∧ firstEarly ∧ ¬lastEarly

def attribution9 : List String := ["א\"ל", "רמי", "בר", "חמא", "לרב", "נחמן", "מכדי", "דרב", "לא", "סבירא", "לך", "משכוני", "נפשך", "אדרב", "למה", "לך", "אמר", "ליה", "לפרושה", "לדרב", "דרב", "הכי", "מתרץ", "לה", "למתניתין"]

def participant (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((attribution9.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav» then decide ((attribution9.drop 6).take 2 = ["מכדי", "דרב"]) else
  false

theorem noSplitVenue (firstCourt : Prop) (lastCourt : Prop) (firstEarly : Prop) (lastEarly : Prop) : (participant «rami-b-hama» = true ∧
     participant «rav» = true) ∧
    (firstCourt → lastCourt → (¬fullFirst firstCourt firstEarly ∧ fullLast lastCourt lastEarly ↔ answer «rav-nachman-b-yaakov» firstCourt lastCourt firstEarly lastEarly)) := by
  refine ⟨by decide, ?_⟩
  unfold fullFirst fullLast answer at *
  grind

theorem venueNotRecoverable  : (participant «rami-b-hama» = true ∧
     participant «rav» = true) ∧
    (¬fullFirst False False ∧ ¬fullFirst True True ∧ fullLast True False ∧ answer «rav-nachman-b-yaakov» True True True False ∧ ¬answer «rav-nachman-b-yaakov» False True False False) := by
  refine ⟨by decide, ?_⟩
  unfold fullFirst fullLast answer at *
  grind

end Talmud.DistinctCourtOaths
