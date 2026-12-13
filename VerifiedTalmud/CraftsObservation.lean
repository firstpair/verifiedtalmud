import VerifiedTalmud.Catalog

namespace Talmud.CraftsObservation
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:10.
MODELING: Yose cites two trades. Test the observed inverse association against an alternative common factor representing favorable market conditions. The latter is a countermodel, not a claim about the narrative. -/

def observed (transmitted : Prop) (continued : Prop) := (transmitted ↔ ¬continued)

def alternative (transmitted : Prop) (continued : Prop) (market : Prop) := (transmitted ↔ ¬market) ∧ (continued ↔ market)

theorem associationReproduced (transmitted : Prop) (continued : Prop) (market : Prop) : alternative transmitted continued market → observed transmitted continued := by
  unfold observed alternative at *
  grind

theorem bothTrades  : alternative False True True ∧ alternative True False False := by
  unfold alternative at *
  grind

end Talmud.CraftsObservation
