import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstStudyError
open Catalog

/- SOURCE: Pesachim 112a:13.
MODELING: Akiva’s counsel and the explanation given with alternate attributions. Assume a corrected text prevents this particular textual error, not all learning errors. -/

def advice (p : Person) (newTopic : Prop) (corrected : Prop) := p=Person.akiva ∧ (newTopic → corrected)

def prevention (corrected : Prop) (earlyError : Prop) := corrected → ¬earlyError

def risk (earlyError : Prop) (persistent : Prop) := earlyError → persistent

def attribution13 : List String := ["אמר", "לו", "אם", "בקשת", "ליחנק", "היתלה", "באילן", "גדול", "וכשאתה", "מלמד", "את", "בנך", "למדהו", "בספר", "מוגה", "מאי", "היא", "אמר", "רבא", "ואיתימא", "רב", "משרשיא", "בחדתא", "שבשתא", "כיון", "דעל", "על"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution13.drop 17).take 3 = ["אמר", "רבא", "ואיתימא"]) else
  if p = «rav-mesharshiya» then decide ((attribution13.drop 20).take 2 = ["רב", "משרשיא"]) else
  false

theorem preventionScope (newTopic : Prop) (corrected : Prop) (earlyError : Prop) (persistent : Prop) : (participant «rava» = true ∧
     participant «rav-mesharshiya» = true) ∧
    (advice Person.akiva newTopic corrected → prevention corrected earlyError → newTopic → ¬(earlyError ∧ persistent)) := by
  refine ⟨by decide, ?_⟩
  unfold advice prevention at *
  grind

theorem observedError (newTopic : Prop) (corrected : Prop) (earlyError : Prop) (persistent : Prop) : (participant «rava» = true ∧
     participant «rav-mesharshiya» = true) ∧
    (newTopic → earlyError → risk earlyError persistent → persistent ∧ (¬advice Person.akiva newTopic corrected ∨ ¬prevention corrected earlyError)) := by
  refine ⟨by decide, ?_⟩
  unfold advice prevention risk at *
  grind

end Talmud.FirstStudyError
