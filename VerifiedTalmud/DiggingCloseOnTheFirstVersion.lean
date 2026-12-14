import VerifiedTalmud.Catalog
/-! 17b:9–10. The flags mark a field designated for pits and Rava’s view. On this version they disagree about a field not designated for pits; the mishna implies one may dig close where there is no pit. The statement is attributed to Abaye, or in another version to Rav Yehuda; a true flag stands for the first attribution. -/
namespace Talmud.DiggingCloseOnTheFirstVersion
open Catalog

def paragraph9 : List String := ["אלא", "להך", "לישנא", "דאמרת", "בשדה", "שאינה", "עשויה", "לבורות", "פליגי", "בשלמא", "לאביי", "ניחא", "אלא", "לרבא", "קשיא"]
def paragraph10 : List String := ["אמר", "לך", "רבא", "הא", "איתמר", "עלה", "אמר", "אביי", "ואיתימא", "רב", "יהודה", "מכותל", "בורו", "שנינו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayDigClose (fieldForPits followRava : Bool) := !fieldForPits && !followRava
def attributed (first : Bool) : Person := if first then «abaye» else «rav-yehudah-b-yechezkel»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 2 = ["בשלמא", "לאביי"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["אלא", "לרבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 3 = ["ואיתימא", "רב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 6 = ["בשלמא", "לאביי", "ניחא", "אלא", "לרבא", "קשיא"]) ∧
    (mayDigClose false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 3 = ["מכותל", "בורו", "שנינו"]) ∧
    (attributed true = «abaye» ∧ attributed false = «rav-yehudah-b-yechezkel» ∧ mayDigClose true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiggingCloseOnTheFirstVersion
