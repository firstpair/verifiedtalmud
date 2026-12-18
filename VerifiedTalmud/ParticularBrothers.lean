import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ParticularBrothers
open Catalog

/- SOURCE: Chullin 107b:20–21.
MODELING: Model the proposed exception by unwillingness to share, and Abaye's response as retaining the general restriction despite an unobservable distinction. Hold table conditions fixed. -/

def exceptional (related : Prop) (particular : Prop) (allowed : Prop) := allowed ↔ ¬related ∨ particular

def response (p : Person) (related : Prop) (allowed : Prop) := p=abaye ∧ (allowed ↔ ¬related)

def attribution20 : List String := ["א\"ל", "רב", "יימר", "בר", "שלמיא", "לאביי", "שני", "אחין", "ומקפידין", "זה", "על", "זה", "מהו"]

def participant (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((attribution20.drop 1).take 4 = ["רב", "יימר", "בר", "שלמיא"]) else
  false

theorem onlyDisputedPair (related : Prop) (particular : Prop) (allowed : Prop) : (participant «rav-yeimar-b-shelemya» = true) ∧
    (response abaye related allowed → (¬exceptional related particular allowed ↔ related ∧ particular)) := by
  refine ⟨by decide, ?_⟩
  unfold exceptional response at *
  grind

theorem hiddenFactCannotChangeDecision (related : Prop) (allowed : Prop) : (participant «rav-yeimar-b-shelemya» = true) ∧
    (response abaye related allowed → ∀ d : Prop, response abaye related d → (allowed ↔ d)) := by
  refine ⟨by decide, ?_⟩
  unfold response at *
  grind

end Talmud.ParticularBrothers
