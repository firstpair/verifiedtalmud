import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriorObligation
open Catalog

/- SOURCE: Arakhin 7a:7–10.
MODELING: Track only Yosef’s distinction between a pending obligation ready for completion and one still requiring preparation. Readiness implies a prior obligation. -/

def attend (p : Person) (prior ready : Prop) := p=«rav-yosef-b-chiyya» ∧ prior ∧ ready

def attribution8 : List String := ["א\"ל", "אביי", "אי", "הכי", "אפילו", "רישא", "נמי", "כגון", "שהיה", "זבחו", "זבוח", "באותה", "שעה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution8.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem early (r : Prop) : (participant «abaye» = true) ∧
    ((attend «rav-yosef-b-chiyya» True r ↔ attend «rav-yosef-b-chiyya» False False) ↔ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold attend at *
  grind

theorem impossible : (participant «abaye» = true) ∧
    (¬∃ f : Prop → Prop, ∀ r, f True ↔ attend «rav-yosef-b-chiyya» True r) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a:=h True
  have b:=h False
  unfold attend at a b; grind

end Talmud.PriorObligation
