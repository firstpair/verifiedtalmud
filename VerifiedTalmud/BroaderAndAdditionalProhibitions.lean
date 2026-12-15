import VerifiedTalmud.Catalog
/-! 14a:1–5. Classify the cited extensions by broader coverage or a newly forbidden use. Restrict attention to these two routes. Apply the stated incompatibility of notar and piggul on one animal. Keep the existing leftover status fixed. -/
namespace Talmud.BroaderAndAdditionalProhibitions
open Catalog

def paragraph1 : List String := ["גמ׳", "נימא", "אית", "ליה", "לר\"מ", "איסור", "חל", "על", "איסור", "נהי", "דאיסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "כולל", "ואיסור", "מוסיף", "אית", "ליה"]
def paragraph2 : List String := ["טהור", "מעיקרא", "לא", "אסור", "אלא", "בחלב", "הוה", "ליה", "טמא", "מיגו", "דאסור", "בחתיכות", "טהורות", "איתוסף", "ביה", "נמי", "איסורא", "עילוי", "חלב"]
def paragraph3 : List String := ["וחלב", "מעיקרא", "לא", "אסור", "אלא", "באכילה", "אקדשיה", "מיגו", "דאיתוסף", "ביה", "איסורא", "דהנאה", "איתוסף", "ביה", "לגבי", "חלב"]
def paragraph4 : List String := ["ואכתי", "להדיוט", "הוא", "אסור", "אבל", "לגבוה", "שרי", "הוה", "ליה", "נותר", "מיגו", "דאיתוסף", "איסורא", "לגבי", "גבוה", "איתוסף", "ביה", "לגבי", "הדיוט", "חל", "עליה", "יוה\"כ", "מיגו", "דאיתוסף", "ביה", "איסור", "לגבי", "חולין", "איתוסף", "ביה", "לגבי", "גבוה"]
def paragraph5 : List String := ["ונתני", "ה'", "חטאות", "ונוקמה", "כגון", "דאכל", "כזית", "פיגול", "בחדא", "בהמה", "קמיירי", "בשתי", "בהמות", "לא", "קמיירי", "ונותר", "ופיגול", "בחדא", "בהמה", "לא", "משכחת", "לה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev added (broader additional : Bool) := broader || additional
abbrev sameOffering (leftover piggul : Bool) := !(leftover && piggul)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 6 = ["איסור", "כולל", "ואיסור", "מוסיף", "אית", "ליה"] ∧
     (words.drop 48).take 5 = ["מיגו", "דאיתוסף", "ביה", "איסורא", "דהנאה"] ∧
     (words.drop 79).take 6 = ["מיגו", "דאיתוסף", "ביה", "איסור", "לגבי", "חולין"]) ∧
    (added b true = true ∧ added true b = true ∧ added false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 97).take 7 = ["בחדא", "בהמה", "קמיירי", "בשתי", "בהמות", "לא", "קמיירי"] ∧
     (words.drop 104).take 7 = ["ונותר", "ופיגול", "בחדא", "בהמה", "לא", "משכחת", "לה"]) ∧
    (sameOffering true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BroaderAndAdditionalProhibitions
