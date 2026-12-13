import VerifiedTalmud.Catalog

namespace Talmud.DistinctCourtOaths
open Catalog

/- SOURCE: Bava Kamma 106a:7–9.
MODELING: Distinguish venue from timing in Rav Nahman's reconstruction of Rav. This is an explanation of another's ruling, not his own endorsement. An early oath precedes the court's requirement. -/

def fullFirst (firstCourt : Prop) (firstEarly : Prop) := firstCourt ∧ ¬firstEarly

def fullLast (lastCourt : Prop) (lastEarly : Prop) := lastCourt ∧ ¬lastEarly

def answer (p : Person) (firstCourt : Prop) (lastCourt : Prop) (firstEarly : Prop) (lastEarly : Prop) := p=«rav-nachman-b-yaakov» ∧ firstCourt ∧ lastCourt ∧ firstEarly ∧ ¬lastEarly

theorem noSplitVenue (firstCourt : Prop) (lastCourt : Prop) (firstEarly : Prop) (lastEarly : Prop) : firstCourt → lastCourt → (¬fullFirst firstCourt firstEarly ∧ fullLast lastCourt lastEarly ↔ answer «rav-nachman-b-yaakov» firstCourt lastCourt firstEarly lastEarly) := by
  unfold fullFirst fullLast answer at *
  grind

theorem venueNotRecoverable  : ¬fullFirst False False ∧ ¬fullFirst True True ∧ fullLast True False ∧ answer «rav-nachman-b-yaakov» True True True False ∧ ¬answer «rav-nachman-b-yaakov» False True False False := by
  unfold fullFirst fullLast answer at *
  grind

end Talmud.DistinctCourtOaths
