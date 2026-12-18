import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DreamInterpretations
open Catalog

/- SOURCE: Berakhot 57b:6.
MODELING: Read expectations associated with Ben Azzai and Ben Zoma as independent implications. They concern what to anticipate, not predicted events. -/

def firstReading (p : Person) (sawA : Prop) (piety : Prop) := p=«shimon-b-azzai» ∧ (sawA → piety)

def secondReading (p : Person) (sawZ : Prop) (wisdom : Prop) := p=«shimon-b-zoma» ∧ (sawZ → wisdom)

def attribution6 : List String := ["שלשה", "תלמידי", "חכמים", "הם", "הרואה", "בן", "עזאי", "בחלום", "יצפה", "לחסידות", "בן", "זומא", "יצפה", "לחכמה", "אחר", "ידאג", "מן", "הפורענות"]

def participant (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((attribution6.drop 14).take 1 = ["אחר"]) else
  false

theorem differentExpectations (sawA : Prop) (sawZ : Prop) (piety : Prop) (wisdom : Prop) : (participant «elisha-ben-abuya» = true) ∧
    (firstReading «shimon-b-azzai» sawA piety → secondReading «shimon-b-zoma» sawZ wisdom → ¬(piety ↔ wisdom) → ¬(sawA ∧ sawZ)) := by
  refine ⟨by decide, ?_⟩
  unfold firstReading secondReading at *
  grind

theorem identifyingAFigure (sawA : Prop) (sawZ : Prop) (piety : Prop) (wisdom : Prop) : (participant «elisha-ben-abuya» = true) ∧
    (firstReading «shimon-b-azzai» sawA piety → secondReading «shimon-b-zoma» sawZ wisdom → sawA ∨ sawZ → ¬wisdom → sawA ∧ piety ∧ ¬sawZ) := by
  refine ⟨by decide, ?_⟩
  unfold firstReading secondReading at *
  grind

end Talmud.DreamInterpretations
