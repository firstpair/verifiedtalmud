import VerifiedTalmud.Catalog
/-! 88b:10–12. The flags mark acting as agents of the ordained judges and a common kind of case such as admissions and loans. Rabbi Tarfon’s teaching is cited by abbreviation and he is not named. Agency covers only common cases; robbery and injury are uncommon. -/
namespace Talmud.CourtsActAsAgentsOnlyForCommonCases
open Catalog

def paragraph10 : List String := ["אביי", "אשכחיה", "לרב", "יוסף", "דיתיב", "וקא", "מעשה", "אגיטי", "א\"ל", "והא", "אנן", "הדיוטות", "אנן", "ותניא", "היה", "ר\"ט", "אומר", "כל", "מקום", "שאתה", "מוצא", "אגוריאות", "של", "עובדי", "כוכבים", "אע\"פ", "שדיניהם", "כדיני", "ישראל", "אי", "אתה", "רשאי", "להיזקק", "להם", "שנאמר", "(שמות", "כא,", "א)", "ואלה", "המשפטים", "אשר", "תשים", "לפניהם", "לפניהם", "ולא", "לפני", "עובדי", "כוכבים", "דבר", "אחר", "לפניהם", "ולא", "לפני", "הדיוטות"]
def paragraph11 : List String := ["א\"ל", "אנן", "שליחותייהו", "קא", "עבדינן", "מידי", "דהוה", "אהודאות", "והלואות"]
def paragraph12 : List String := ["אי", "הכי", "גזילות", "וחבלות", "נמי", "כי", "עבדינן", "שליחותייהו", "במילתא", "דשכיחא", "במילתא", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mayAct (asAgents commonCase : Bool) := asAgents && commonCase

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אשכחיה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["לרב", "יוסף", "דיתיב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 55).take 8 = ["אנן", "שליחותייהו", "קא", "עבדינן", "מידי", "דהוה", "אהודאות", "והלואות"]) ∧
    (mayAct a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 71).take 8 = ["במילתא", "דשכיחא", "במילתא", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו:"]) ∧
    (mayAct a false = false ∧ mayAct true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CourtsActAsAgentsOnlyForCommonCases
