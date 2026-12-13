import VerifiedTalmud.Catalog
/-! 72a:2. Whether a dispute over a boundary carries over to writs of divorce. -/
namespace Talmud.DivorceBoundary
open Catalog

def words : List String := ["אמר", "רב", "פפא", "כמחלוקת", "ליוחסין", "כך", "מחלוקת", "לענין", "גיטין", "ורב", "יוסף", "אמר", "מחלוקת", "ליוחסין", "אבל", "לגיטין", "דברי", "הכל", "עד", "ארבא", "תניינא", "דגישרא"]

def contested (p : Person) (writ : Bool) := decide (p = «rav-pappa») || (decide (p = «rav-yosef-b-chiyya») && !writ)
theorem shared : contested «rav-pappa» false = true ∧ contested «rav-yosef-b-chiyya» false = true ∧
    words[4]? = words[13]? ∧ words.drop 16 = ["דברי","הכל","עד","ארבא","תניינא","דגישרא"] := by decide
theorem split (w : Bool) : contested «rav-pappa» w ≠ contested «rav-yosef-b-chiyya» w ↔ w = true := by cases w <;> decide

end Talmud.DivorceBoundary
