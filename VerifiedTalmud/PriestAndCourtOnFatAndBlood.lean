import VerifiedTalmud.Catalog
/-! 7b:3–5. Take the ruling of the anointed priest and that of the court to differ in grounds and required offerings. On the conditional branch after the two fats are grouped together, compare the two proposed tests without deciding between them. -/
namespace Talmud.PriestAndCourtOnFatAndBlood
open Catalog

def paragraph3 : List String := ["פשיטא", "הוא", "בחלב", "והן", "בעבודת", "כוכבים", "חטא", "בפני", "עצמו", "הוא", "דהא", "חלוקין", "בטעמייהו", "וחלוקין", "בקרבנות", "דהוא", "בפר", "והן", "בפר", "ושעיר", "דהא", "קא", "מייתו", "הני", "שעיר", "והוא", "לא", "מייתי", "וכל", "שכן", "הוא", "בעבודת", "כוכבים", "והן", "בחלב", "דחלוקין", "בקרבנותיהן", "[לגמרי]", "דהוא", "שעירה", "ואינהו", "פר"]
def paragraph4 : List String := ["אלא", "הוא", "בחלב", "המכסה", "את", "הקרב", "והן", "בחלב", "שעל", "הדקין", "מהו", "מי", "אמרינן", "אף", "על", "גב", "דקרבנן", "שוה", "כיון", "דמתרי", "קראי", "קאתו", "הא", "פליגין", "בטעמייהו", "או", "דלמא", "שם", "חלב", "אחד", "הוא"]
def paragraph5 : List String := ["אם", "תמצא", "לומר", "שם", "חלב", "אחד", "הוא", "הוא", "בחלב", "והן", "בדם", "מהו", "מי", "אמרינן", "בטעמייהו", "הא", "פליגין", "או", "דלמא", "כיון", "דשוין", "בקרבן", "בתר", "קרבן", "אזלינן", "תיקו:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev separate (followOffering distinctGrounds distinctOfferings : Bool) := if followOffering then distinctOfferings else distinctGrounds

theorem textualCase (f : Bool) :
    ((words.drop 1).take 14 = ["הוא", "בחלב", "והן", "בעבודת", "כוכבים", "חטא", "בפני", "עצמו", "הוא", "דהא", "חלוקין", "בטעמייהו", "וחלוקין", "בקרבנות"]) ∧
    (separate f true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 67).take 6 = ["או", "דלמא", "שם", "חלב", "אחד", "הוא"] ∧
     (words.drop 80).take 5 = ["הוא", "בחלב", "והן", "בדם", "מהו"] ∧
     (words.drop 90).take 9 = ["או", "דלמא", "כיון", "דשוין", "בקרבן", "בתר", "קרבן", "אזלינן", "תיקו:"]) ∧
    (separate f true false = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PriestAndCourtOnFatAndBlood
