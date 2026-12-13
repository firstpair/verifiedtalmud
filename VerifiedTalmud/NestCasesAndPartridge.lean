import VerifiedTalmud.Catalog
/-! 138b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.NestCasesAndPartridge
open Catalog

def words : List String := ["איזהו", "שאינו", "מזומן", "כגון", "אווזין", "ותרנגולים", "שקננו", "בפרדס", "אבל", "אם", "קננו", "בבית", "וכן", "יוני", "הרדסיאות", "פטור", "משילוח", "עוף", "טמא", "פטור", "מלשלח", "עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור", "וטהור", "רובץ", "על", "ביצי", "עוף", "טמא", "פטור", "מלשלח", "קורא", "זכר", "רבי", "אליעזר", "מחייב", "וחכמים", "פוטרין:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-eliezer-b-hyrcanus» then atWords ["רבי", "אליעזר"] else
  []

theorem premise :
    witness «rabbi-eliezer-b-hyrcanus» = [38] ∧
    atWords ["שקננו", "בפרדס"] = [6] ∧
    atWords ["אם", "קננו", "בבית"] = [9] ∧
    atWords ["קורא", "זכר", "רבי", "אליעזר", "מחייב", "וחכמים", "פוטרין:"] = [36] := by decide

theorem analysis :
    witness «rabbi-eliezer-b-hyrcanus» = [38] ∧
    atWords ["עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור"] = [21] ∧
    atWords ["וטהור", "רובץ", "על", "ביצי", "עוף", "טמא", "פטור", "מלשלח"] = [28] ∧
    atWords ["קורא", "זכר"] = [36] := by decide

end Talmud.NestCasesAndPartridge
