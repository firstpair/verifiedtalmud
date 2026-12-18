import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MortarCounterargument
open Catalog

/- SOURCE: Niddah 36b:24.
MODELING: Sheila bar Avina supplies a second failure mode in the metaphor. Do not identify the speaker with the tanna whose names he invokes. -/

def vulnerable (p : Person) (rot : Prop) (fracture : Prop) := p=«sheila-b-avina» ∧ (rot ∨ fracture)

def attribution24 : List String := ["א\"ל", "אנא", "איסי", "בן", "יהודה", "דהוא", "איסי", "בן", "גור", "אריה", "דהוא", "איסי", "בן", "גמליאל", "דהוא", "איסי", "בן", "מהללאל", "אסיתא", "דנחשא", "דלא", "שליט", "ביה", "רקבא", "א\"ל", "ואנא", "שילא", "בר", "אבינא", "בוכנא", "דפרזלא", "דמתבר", "אסיתא", "דנחשא"]

def participant (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((attribution24.drop 2).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem residualRisk (rot : Prop) (fracture : Prop) : (participant «issi-b-yehudah» = true) ∧
    (¬rot → (vulnerable «sheila-b-avina» rot fracture ↔ fracture)) := by
  refine ⟨by decide, ?_⟩
  unfold vulnerable at *
  grind

theorem counterexampleCondition (rot : Prop) (fracture : Prop) : (participant «issi-b-yehudah» = true) ∧
    (vulnerable «sheila-b-avina» rot fracture ∧ ¬rot ↔ fracture ∧ ¬rot) := by
  refine ⟨by decide, ?_⟩
  unfold vulnerable at *
  grind

end Talmud.MortarCounterargument
