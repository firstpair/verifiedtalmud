import VerifiedTalmud.Catalog
/-! 62b:14–16. Each word alone leaves a wrong shape open, round or elongated. Rav Yehuda and Rabbi Abahu each cite one of the words. Assume the ramp and the altar are each thirty-two cubits long, which gives the sixty-four of the objection. The ramp overhangs the base and the ledge by one cubit each. -/
namespace Talmud.RampAndAltarLength
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יהודה", "שני", "כבשים", "קטנים", "יוצאין", "מן", "הכבש", "שבהן", "פונים", "ליסוד", "ולסובב", "ומובדלין", "מן", "המזבח", "מלא", "נימא", "משום", "שנאמר", "סביב", "ורבי", "אבהו", "אמר", "רבוע"]
def paragraph15 : List String := ["ואיצטריך", "למכתב", "סביב", "ואיצטריך", "למכתב", "רבוע", "דאי", "כתב", "רחמנא", "סביב", "הוה", "אמינא", "דעגיל", "מעגל", "כתב", "רחמנא", "רבוע", "ואי", "כתב", "רחמנא", "רבוע", "הוה", "אמינא", "דאריך", "וקטין", "כתב", "רחמנא", "סביב"]
def paragraph16 : List String := ["תנן", "התם", "הכבש", "והמזבח", "ששים", "ושתים", "הני", "שיתין", "וארבעה", "הוו", "נמצא", "פורח", "אמה", "על", "יסוד", "ואמה", "על", "סובב"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fits (around square : Bool) := around && square

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 22).take 1 = ["אבהו"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 37).take 5 = ["דעגיל", "מעגל", "כתב", "רחמנא", "רבוע"] ∧
     (words.drop 48).take 5 = ["דאריך", "וקטין", "כתב", "רחמנא", "סביב"]) ∧
    (fits a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (r m : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 55).take 4 = ["הכבש", "והמזבח", "ששים", "ושתים"] ∧
     (words.drop 59).take 4 = ["הני", "שיתין", "וארבעה", "הוו"] ∧
     (words.drop 63).take 8 = ["נמצא", "פורח", "אמה", "על", "יסוד", "ואמה", "על", "סובב"]) ∧
    (r = 32 → m = 32 → r + m = 64 ∧ r + m - 2 = 62) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RampAndAltarLength
