import VerifiedTalmud.Catalog
/-! 68a:11–12. The flags mark the period after the destruction and the time after midday on the day of waving. The ordinance covers the whole day of waving. -/
namespace Talmud.WavingDayProhibition
open Catalog

def paragraph11 : List String := ["מתני׳", "משקרב", "העומר", "הותר", "חדש", "מיד", "הרחוקים", "מותרין", "מחצות", "היום", "ולהלן", "משחרב", "בהמ\"ק", "התקין", "ר'", "יוחנן", "בן", "זכאי", "שיהא", "יום", "הנף", "כולו", "אסור"]
def paragraph12 : List String := ["אמר", "ר'", "יהודה", "והלא", "מן", "התורה", "הוא", "אסור", "שנאמר", "(ויקרא", "כג,", "יד)", "עד", "עצם", "היום", "הזה", "מפני", "מה", "הרחוקים", "מותרין", "מחצות", "היום", "ולהלן", "מפני", "שהן", "יודעין", "שאין", "ב\"ד", "מתעצלין", "בו:"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedAt (afterTemple afterMidday : Bool) := !afterTemple && afterMidday

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 15).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["הרחוקים", "מותרין", "מחצות", "היום", "ולהלן"]) ∧
    (permittedAt false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["שיהא", "יום", "הנף", "כולו", "אסור"]) ∧
    (permittedAt true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WavingDayProhibition
