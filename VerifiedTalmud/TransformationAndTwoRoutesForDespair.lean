import VerifiedTalmud.Catalog
/-! 66a:6, 66a:7–8, 66a:9–10. Compare dyeing the first shearing before transfer with turning stolen wool into garments. Both remove a duty to give the original object. Only the stolen-wool example is used here for a money debt. A finder takes lawfully after despair. Rabba’s first possibility transfers the result to a thief even though possession began wrongfully. Restrict the lawful case to that order of events. Rabba’s second route would aid those who return what they stole by allowing monetary restitution. Rav Yosef denies even a rabbinic acquisition through despair alone. Compare their outcomes for a thief. -/
namespace Talmud.TransformationAndTwoRoutesForDespair
open Catalog

def paragraph6 : List String := ["א\"נ", "לא", "הספיק", "ליתנו", "לו", "עד", "שצבעו", "פטור", "אלמא", "שינוי", "קונה"]
def paragraph7 : List String := ["יאוש", "אמרי", "רבנן", "דניקני", "מיהו", "לא", "ידעינן", "אי", "דאורייתא", "אי", "דרבנן"]
def paragraph8 : List String := ["אי", "דאורייתא", "מידי", "דהוה", "אמוצא", "אבידה", "מוצא", "אבידה", "לאו", "כיון", "דמייאש", "מרה", "מינה", "מקמי", "דתיתי", "לידיה", "קני", "ליה", "האי", "נמי", "כיון", "דמייאש", "מרה", "קני", "ליה", "אלמא", "קני"]
def paragraph9 : List String := ["או", "דלמא", "לא", "דמיא", "לאבידה", "אבידה", "הוא", "דכי", "אתאי", "לידיה", "בהתירא", "אתיא", "לידיה", "אבל", "האי", "כיון", "דבאיסורא", "אתאי", "לידיה", "מדרבנן", "הוא"]
def paragraph10 : List String := ["דאמור", "רבנן", "ניקני", "מפני", "תקנת", "השבים"]
def context66ap4 : List String := ["אמר", "רבה", "שינוי", "קונה", "כתיבא", "ותנינא", "כתיבא", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "אשר", "גזל", "מה", "ת\"ל", "אשר", "גזל", "אם", "כעין", "שגזל", "יחזיר", "ואם", "לאו", "דמים", "בעלמא", "בעי", "שלומי"]
def context66ap11 : List String := ["ורב", "יוסף", "אמר", "יאוש", "אינו", "קונה", "ואפילו", "מדרבנן:"]
def context66ap5 : List String := ["תנינא", "הגוזל", "עצים", "ועשאן", "כלים", "צמר", "ועשאן", "בגדים", "משלם", "כשעת", "הגזילה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def inKind (changed : Bool) := !changed
def byAnalogy (strict lawful despair : Bool) := despair && (!strict || lawful)
def byRemedy (ordained lawful despair : Bool) :=
  byAnalogy true lawful despair || (ordained && despair)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context66ap4.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context66ap11.drop 0).take 3 = ["ורב", "יוסף", "אמר"]) else
  false

theorem dye (dyed sewn : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context66ap5.drop 5).take 6 = ["צמר", "ועשאן", "בגדים", "משלם", "כשעת", "הגזילה"] ∧
     (words.drop 5).take 6 = ["עד", "שצבעו", "פטור", "אלמא", "שינוי", "קונה"]) ∧
    (inKind dyed = inKind sewn ↔ dyed = sewn) := by
  refine ⟨by decide, ?_⟩
  cases dyed <;> cases sewn <;> decide

theorem finding (lawful despair : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 6 = ["לא", "ידעינן", "אי", "דאורייתא", "אי", "דרבנן"] ∧
     (words.drop 35).take 5 = ["מקמי", "דתיתי", "לידיה", "קני", "ליה"]) ∧
    (byAnalogy false lawful despair ≠ byAnalogy true lawful despair ↔ lawful = false ∧ despair = true) := by
  refine ⟨by decide, ?_⟩
  cases lawful <;> cases despair <;> decide

theorem repentance (despair : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 64).take 6 = ["כיון", "דבאיסורא", "אתאי", "לידיה", "מדרבנן", "הוא"] ∧
     (words.drop 73).take 3 = ["מפני", "תקנת", "השבים"]) ∧
    (byRemedy true false despair = byAnalogy false false despair ∧ (byRemedy true false despair ≠ byRemedy false false despair ↔ despair = true)) := by
  refine ⟨by decide, ?_⟩
  cases despair <;> decide

end Talmud.TransformationAndTwoRoutesForDespair
