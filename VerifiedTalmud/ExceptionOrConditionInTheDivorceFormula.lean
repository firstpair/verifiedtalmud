import VerifiedTalmud.Catalog
/-! 82a:7–11. True represents an exception. Outside the disputed case, both accept a condition or both reject a reservation, respectively. Model the implication Ravina challenges, varying the other houses’ impurity status hypothetically. Leave Ravina unnumbered. -/
namespace Talmud.ExceptionOrConditionInTheDivorceFormula
open Catalog

def paragraph7 : List String := ["מתני׳", "המגרש", "את", "אשתו", "ואמר", "לה", "הרי", "את", "מותרת", "לכל", "אדם", "אלא", "לפלוני", "ר'", "אליעזר", "מתיר", "וחכמים", "אוסרים", "כיצד", "יעשה", "יטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הרי", "את", "מותרת", "לכל", "אדם", "כתבו", "בתוכו", "אע\"פ", "שחזר", "ומחקו", "פסול:"]
def paragraph8 : List String := ["גמ׳", "איבעיא", "להו", "האי", "אלא", "חוץ", "הוא", "או", "על", "מנת", "הוא"]
def paragraph9 : List String := ["חוץ", "הוא", "ובחוץ", "הוא", "דפליגי", "רבנן", "עליה", "דר'", "אליעזר", "דהא", "שייר", "לה", "בגט", "אבל", "בעל", "מנת", "מודו", "ליה", "מידי", "דהוה", "אכל", "תנאי", "דעלמא"]
def paragraph10 : List String := ["או", "דלמא", "על", "מנת", "הוא", "ובע\"מ", "הוא", "דפליג", "ר'", "אליעזר", "אדרבנן", "אבל", "בחוץ", "מודה", "דהא", "שייר", "לה", "בגט"]
def paragraph11 : List String := ["אמר", "רבינא", "ת\"ש", "כל", "הבתים", "מטמאין", "בנגעים", "אלא", "של", "עובדי", "כוכבים", "אי", "אמרת", "בשלמא", "חוץ", "הוא", "שפיר", "אלא", "אי", "אמרת", "על", "מנת", "הוא", "על", "מנת", "דלא", "מיטמו", "בתי", "עובדי", "כוכבים", "הוא", "דמיטמו", "בתי", "ישראל", "הא", "מיטמו", "בתי", "עובדי", "כוכבים", "לא", "מטמאי", "בתי", "ישראל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev valid (meansException exceptionCase eliezer : Bool) := if meansException == exceptionCase then eliezer else !exceptionCase
abbrev conditionalReading (otherImpure : Bool) := !otherImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (x c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 12 = ["הרי", "את", "מותרת", "לכל", "אדם", "אלא", "לפלוני", "ר'", "אליעזר", "מתיר", "וחכמים", "אוסרים"] ∧
     (words.drop 42).take 7 = ["אלא", "חוץ", "הוא", "או", "על", "מנת", "הוא"] ∧
     (words.drop 62).take 5 = ["אבל", "בעל", "מנת", "מודו", "ליה"] ∧
     (words.drop 83).take 7 = ["אבל", "בחוץ", "מודה", "דהא", "שייר", "לה", "בגט"]) ∧
    (valid x c true ≠ valid x c false ↔ x = c) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 90).take 11 = ["אמר", "רבינא", "ת\"ש", "כל", "הבתים", "מטמאין", "בנגעים", "אלא", "של", "עובדי", "כוכבים"] ∧
     (words.drop 124).take 9 = ["הא", "מיטמו", "בתי", "עובדי", "כוכבים", "לא", "מטמאי", "בתי", "ישראל"]) ∧
    (conditionalReading false = true ∧ conditionalReading true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExceptionOrConditionInTheDivorceFormula
