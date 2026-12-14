import VerifiedTalmud.Catalog
/-! 2a:2–3. The second flag marks a date that falls on Sunday, when a virgin is not married. The Mishnah’s Wednesday rule excuses the delay. -/
namespace Talmud.WednesdayAndMaintenance
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "מפני", "מה", "אמרו", "בתולה", "נשאת", "ליום", "הרביעי", "לפי", "ששנינו", "הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו", "ואוכלות", "בתרומה"]
def paragraph3 : List String := ["יכול", "הגיע", "זמן", "באחד", "בשבת", "יהא", "מעלה", "לה", "מזונות", "לכך", "שנינו", "בתולה", "נשאת", "ליום", "הרביעי"]

def words : List String := paragraph2 ++ paragraph3
abbrev maintenance (timeArrived onSunday : Bool) := timeArrived && !onSunday

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 4 = ["אמר", "רב", "יוסף", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 6 = ["הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו"]) ∧
    (maintenance t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 9 = ["יכול", "הגיע", "זמן", "באחד", "בשבת", "יהא", "מעלה", "לה", "מזונות"]) ∧
    (maintenance true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WednesdayAndMaintenance
