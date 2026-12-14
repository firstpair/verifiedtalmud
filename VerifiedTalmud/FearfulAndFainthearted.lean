import VerifiedTalmud.Catalog
/-! 44a:10–11. A true flag marks the first year. The second verse excludes every kind of service for him. The flags record fear of battle and fear on account of sins. -/
namespace Talmud.FearfulAndFainthearted
open Catalog

def paragraph10 : List String := ["ת\"ר", "(דברים", "כד,", "ה)", "לא", "יצא", "בצבא", "יכול", "בצבא", "הוא", "דלא", "יצא", "אבל", "יספיק", "מים", "ומזון", "ויתקן", "הדרכים", "תלמוד", "לומר", "(דברים", "כד,", "ה)", "ולא", "יעבור", "עליו", "לכל", "דבר", "יכול", "שאני", "מרבה", "אף", "הבונה", "בית", "ולא", "חנכו", "נטע", "כרם", "ולא", "חללו", "ארס", "אשה", "ולא", "לקחה", "ת\"ל", "עליו", "עליו", "אי", "אתה", "מעביר", "אבל", "אתה", "מעביר", "על", "אחרים", "ומאחר", "דכתב", "לא", "יעבור", "לא", "יצא", "בצבא", "למה", "לי", "לעבור", "עליו", "בשני", "לאוין"]
def paragraph11 : List String := ["מתני׳", "(דברים", "כ,", "ח)", "ויספו", "השוטרים", "לדבר", "אל", "העם", "וגו'", "ר'", "עקיבא", "אומר", "הירא", "ורך", "הלבב", "כמשמעו", "שאינו", "יכול", "לעמוד", "בקשרי", "המלחמה", "ולראות", "חרב", "שלופה", "רבי", "יוסי", "הגלילי", "אומר", "הירא", "ורך", "הלבב", "זהו", "המתיירא", "מן", "העבירות", "שבידו", "לפיכך", "תלתה", "לו", "התורה", "את", "כל", "אלו", "שיחזור", "בגללן"]

def words : List String := paragraph10 ++ paragraph11
abbrev serves (firstYear : Bool) := !firstYear
abbrev akivaReturns (battle _sin : Bool) := battle
abbrev galileanReturns (_battle sin : Bool) := sin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 79).take 1 = ["עקיבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 94).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 12).take 6 = ["אבל", "יספיק", "מים", "ומזון", "ויתקן", "הדרכים"]) ∧
    (serves f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 85).take 5 = ["שאינו", "יכול", "לעמוד", "בקשרי", "המלחמה"] ∧
     (words.drop 100).take 5 = ["זהו", "המתיירא", "מן", "העבירות", "שבידו"]) ∧
    (akivaReturns b s ≠ galileanReturns b s ↔ b ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.FearfulAndFainthearted
