import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AkavyaCourtyardReading
open Catalog

/- SOURCE: Pesachim 64b:7.
MODELING: Rival denotes a person equal to Akavya in both praised qualities. Compare Abaye's and Rava's readings of the courtyard clause without deriving discipline from personal merit. -/

def comparison (p : Person) (rival : Prop) := p=«akavyah-b-mahalalel» ∧ ¬rival

def automatic (p : Person) (rival : Prop) (agents : Prop) := p=abaye ∧ ¬agents ∧ ¬rival

def human (p : Person) (rival : Prop) (agents : Prop) := p=rava ∧ agents ∧ ¬rival

def attribution7 : List String := ["והא", "דתנן", "א\"ר", "יהודה", "ח\"ו", "שעקביא", "בן", "מהללאל", "נתנדה", "שאין", "עזרה", "ננעלת", "על", "כל", "אדם", "בישראל", "בחכמה", "וביראת", "חטא", "כעקביא", "בן", "מהללאל", "אביי", "מתרץ", "לטעמיה", "ורבא", "מתרץ", "לטעמיה", "אביי", "מתרץ", "לטעמיה", "אין", "בעזרה", "בשעה", "שננעלה", "על", "כל", "אדם", "בישראל", "בחכמה", "וביראת", "חטא", "כעקביא", "בן", "מהללאל", "רבא", "מתרץ", "לטעמיה", "אין", "בעזרה", "בשעה", "שנועלין", "אותה", "על", "כל", "ישראל", "בחכמה", "וביראת", "חטא", "כעקביא", "בן", "מהללאל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution7.drop 2).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem invariantPraise (rival : Prop) (agents : Prop) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((automatic abaye rival agents ∨ human rava rival agents) ↔ comparison «akavyah-b-mahalalel» rival) := by
  refine ⟨by decide, ?_⟩
  unfold comparison automatic human at *
  grind

theorem exclusiveInterpretations (rival : Prop) (agents : Prop) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (comparison «akavyah-b-mahalalel» rival → (automatic abaye rival agents ↔ ¬human rava rival agents)) := by
  refine ⟨by decide, ?_⟩
  unfold comparison automatic human at *
  grind

end Talmud.AkavyaCourtyardReading
