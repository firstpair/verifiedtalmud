import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalDoubtResolution
open Catalog

/- SOURCE: Beitzah 24b:1–4.
MODELING: Assume disjoint certainty of capture before the festival and certainty on it. Compare the inferred permission in doubt with the resolution adopted in Shmuel's report. -/

def lenient (festival : Prop) := ¬festival

def decision (p : Person) (prior : Prop) := p=«shmuel-(amora)» ∧ prior

def attribution4 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "שמעון", "בן", "אלעזר:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution4.drop 6).take 4 = ["כרבי", "שמעון", "בן", "אלעזר:"]) else
  false

theorem doubtSingledOut (prior : Prop) (festival : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (lenient festival ∧ ¬decision «shmuel-(amora)» prior ↔ ¬festival ∧ ¬prior) := by
  refine ⟨by decide, ?_⟩
  unfold lenient decision at *
  grind

theorem resolvedEvidence (prior : Prop) (festival : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    ((prior ↔ ¬festival) → (lenient festival ↔ decision «shmuel-(amora)» prior)) := by
  refine ⟨by decide, ?_⟩
  unfold lenient decision at *
  grind

end Talmud.FestivalDoubtResolution
