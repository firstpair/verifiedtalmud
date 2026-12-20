import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:13, 111a:14, 111a:15. Read the reported spirit attribution as a two-way textual case split with a strict first participant. No claim about efficacy or causation is assumed. In the reported interpretation of Psalm 23 by Yitzḥak, another palm’s overlapping shade removes this description in the field. Keep the moonlight example separate. For the baraita’s warning to distinguish the courtyard from the field, it must cover the overlapping-shadow case as well. This checks the textual inference alone. -/
namespace Talmud.OrderingTheEncounterAndTheTwoShadows
open Catalog

def paragraph13 : List String := ["האי", "מאן", "דפגע", "באיתתא", "בעידנא", "דסלקא", "מטבילת", "מצוה", "אי", "איהו", "קדים", "ומשמש", "אחדא", "ליה", "לדידיה", "רוח", "זנונים", "אי", "איהי", "קדמה", "ומשמשה", "אחדא", "לה", "לדידה", "רוח", "זנונים", "מאי", "תקנתיה", "לימא", "הכי", "(תהלים", "קז,", "מ)", "שופך", "בוז", "על", "נדיבים", "ויתעם", "בתוהו", "לא", "דרך"]
def paragraph14 : List String := ["א\"ר", "יצחק", "מאי", "דכתיב", "(תהלים", "כג,", "ד)", "גם", "כי", "אלך", "בגיא", "צלמות", "לא", "אירא", "רע", "כי", "אתה", "עמדי", "זה", "הישן", "בצל", "דקל", "יחידי", "ובצל", "לבנה", "ובצל", "דקל", "יחידי", "לא", "אמרן", "אלא", "דלא", "נפיל", "טולא", "דחבריה", "עילויה", "אבל", "נפל", "טולא", "דחבריה", "עילויה", "לית", "לן", "בה"]
def paragraph15 : List String := ["אלא", "הא", "דתניא", "הישן", "בצל", "דקל", "יחידי", "בחצר", "והישן", "בצל", "לבנה", "דמו", "בראשו", "היכי", "דמי", "אי", "לימא", "דלא", "נפל", "טולא", "דחבריה", "עילויה", "אפילו", "בשדה", "נמי", "אלא", "לאו", "שמע", "מינה", "בחצר", "אף", "על", "גב", "דנפיל", "טולא", "דחבריה", "עילויה", "שמע", "מינה"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15

def attributed (heFirst : Bool) := (heFirst, !heFirst)
def palm (yard overlap : Bool) := yard || !overlap

def inPassage (p : Person) : Bool :=
  if p = «yitzhak-on-the-solitary-palm» then decide ((words.drop 42).take 3 = ["יצחק", "מאי", "דכתיב"]) else
  false

theorem ordering (h : Bool) :
    ((words.drop 8).take 7 = ["אי", "איהו", "קדים", "ומשמש", "אחדא", "ליה", "לדידיה"] ∧
     (words.drop 17).take 7 = ["אי", "איהי", "קדמה", "ומשמשה", "אחדא", "לה", "לדידה"]) ∧
    ((attributed h).1 ≠ (attributed h).2 ∧ attributed (!h) = (attributed h).swap) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem overlap (o : Bool) :
    (inPassage «yitzhak-on-the-solitary-palm» = true ∧
     (words.drop 77).take 8 = ["אבל", "נפל", "טולא", "דחבריה", "עילויה", "לית", "לן", "בה"]) ∧
    (palm false o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem courtyard (o : Bool) :
    (inPassage «yitzhak-on-the-solitary-palm» = true ∧
     (words.drop 114).take 8 = ["בחצר", "אף", "על", "גב", "דנפיל", "טולא", "דחבריה", "עילויה"]) ∧
    (palm true o ≠ palm false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OrderingTheEncounterAndTheTwoShadows
