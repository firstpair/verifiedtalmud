import VerifiedTalmud.Catalog
/-! 12a:8. The count of officials is thirteen whether the additional person is a supervisor or serves an intercalary month. The passage leaves the two readings unassigned between Rav Yehuda and Rav Naḥman. Unlike the headcount, the count of monthly assignments identifies the reading uniquely. It does not identify which of the two sages proposed it. -/
namespace Talmud.SolomonsAdditionalOfficer
open Catalog

def words : List String := ["מאי", "משמע", "דהאי", "נציב", "לישנא", "דירחא", "הוא", "דכתיב", "(מלכים", "א", "ד,", "ז)", "ולשלמה", "שנים", "עשר", "נציבים", "על", "כל", "ישראל", "וכלכלו", "את", "המלך", "ואת", "(אנשיו)", "חדש", "בשנה", "והכתיב", "(מלכים", "א", "ד,", "יט)", "ונציב", "אחד", "[אשר]", "בארץ", "רב", "יהודה", "ורב", "נחמן", "חד", "אמר", "אחד", "ממונה", "על", "כולם", "וחד", "אמר", "כנגד", "חדש", "העיבור"]

def monthly (leapOfficer : Bool) := if leapOfficer then 13 else 12
def supervisor (leapOfficer : Bool) := if leapOfficer then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 12).take 1 = ["ולשלמה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 35).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 37).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 4 = ["ולשלמה", "שנים", "עשר", "נציבים"] ∧
     (words.drop 31).take 4 = ["ונציב", "אחד", "[אשר]", "בארץ"] ∧
     (words.drop 39).take 11 = ["חד", "אמר", "אחד", "ממונה", "על", "כולם", "וחד", "אמר", "כנגד", "חדש", "העיבור"]) ∧
    (monthly x + supervisor x = 13) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x y : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 35).take 15 = ["רב", "יהודה", "ורב", "נחמן", "חד", "אמר", "אחד", "ממונה", "על", "כולם", "וחד", "אמר", "כנגד", "חדש", "העיבור"]) ∧
    (monthly x = monthly y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.SolomonsAdditionalOfficer
