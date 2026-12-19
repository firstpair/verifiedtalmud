import VerifiedTalmud.Catalog
/-! 29a:7–8. Abaye’s reading of the dispute is applied to the baraita involving Rabbi Meir. Count examples of harm during a fall and afterward separately, leaving the during-fall camel example open. It fills the later place. The proposal at 29a:11 supplies the earlier one when the owner stumbles and the camel trips over him. -/
namespace Talmud.ASecondTimeForTheCamel
open Catalog

def paragraph7 : List String := ["ומדמתניתין", "בתרתי", "ברייתא", "נמי", "בתרתי"]
def paragraph8 : List String := ["בשלמא", "כדו", "משכחת", "לה", "או", "בשעת", "נפילה", "או", "לאחר", "נפילה", "אלא", "גמלו", "בשלמא", "לאחר", "נפילה", "משכחת", "לה", "במפקיר", "נבלתו", "אלא", "בשעת", "נפילה", "היכי", "משכחת", "לה"]

def words : List String := paragraph7 ++ paragraph8
def context29ap3 : List String := ["אלא", "אמר", "אביי", "בתרתי", "פליגי", "פליגי", "בשעת", "נפילה", "ופליגי", "לאחר", "נפילה"]
def context29ap2 : List String := ["ומודים", "חכמים", "לר\"מ", "באבנו", "סכינו", "ומשאו", "שהניחן", "בראש", "גגו", "ונפלו", "ברוח", "מצויה", "והזיקו", "שהוא", "חייב", "ומודה", "ר\"מ", "לרבנן", "במעלה", "קנקנין", "על", "הגג", "ע\"מ", "לנגבן", "ונפלו", "ברוח", "שאינה", "מצויה", "והזיקו", "שהוא", "פטור"]
def context29ap11 : List String := ["אלא", "משכחת", "לה", "דאתקיל", "ואתקילה", "ביה", "גמלא"]
def represented (camel after chain : Bool) := !camel || after || chain
def paired (camel chain : Bool) := represented camel false chain && represented camel true chain
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context29ap3.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-meir» then decide ((context29ap2.drop 0).take 3 = ["ומודים", "חכמים", "לר\"מ"]) else
  false

theorem textualCase (camel chain : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["ומדמתניתין", "בתרתי", "ברייתא", "נמי", "בתרתי"] ∧
     (words.drop 6).take 9 = ["כדו", "משכחת", "לה", "או", "בשעת", "נפילה", "או", "לאחר", "נפילה"]) ∧
    (paired camel chain = false ↔ camel = true ∧ chain = false) := by
  refine ⟨by decide, ?_⟩
  cases camel <;> cases chain <;> decide

theorem consequence (chain : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 6 = ["לאחר", "נפילה", "משכחת", "לה", "במפקיר", "נבלתו"] ∧
     (words.drop 24).take 6 = ["אלא", "בשעת", "נפילה", "היכי", "משכחת", "לה"]) ∧
    (((context29ap11.drop 3).take 4 = ["דאתקיל", "ואתקילה", "ביה", "גמלא"]) ∧ (represented true true false = true ∧ paired true chain = chain ∧ paired false chain = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases chain <;> decide

end Talmud.ASecondTimeForTheCamel
