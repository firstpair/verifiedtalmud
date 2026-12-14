import VerifiedTalmud.Catalog
/-! 84a:7–8. The first flag marks concern that the condition will be broken tomorrow, the second a vow made on that condition. Rav Yehuda is concerned, so sleep today is forbidden; without such a vow it is permitted. Rav Naḥman has no concern for tomorrow, so the vow does not stop him today. -/
namespace Talmud.SleepTodayLestTomorrow
open Catalog

def paragraph7 : List String := ["וכי", "תימא", "אפשר", "דמינסבא", "היום", "ומיגרשה", "למחר", "ומקיימא", "לתנאה", "ולהך", "דפליגת", "עליה", "דרב", "יהודה", "קמדמית", "ליה", "דאתמר", "קונם", "עיני", "בשינה", "היום", "אם", "אישן", "למחר", "אמר", "רב", "יהודה", "אל", "יישן", "היום", "שמא", "יישן", "למחר"]
def paragraph8 : List String := ["ורב", "נחמן", "אמר", "יישן", "היום", "ואין", "חוששין", "שמא", "יישן", "למחר"]

def words : List String := paragraph7 ++ paragraph8
abbrev maySleepToday (worryAboutTomorrow conditionalVow : Bool) : Bool := !(worryAboutTomorrow && conditionalVow)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 33).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 6 = ["אל", "יישן", "היום", "שמא", "יישן", "למחר"]) ∧
    (maySleepToday true true = false ∧ maySleepToday w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 36).take 7 = ["יישן", "היום", "ואין", "חוששין", "שמא", "יישן", "למחר"]) ∧
    (maySleepToday false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SleepTodayLestTomorrow
