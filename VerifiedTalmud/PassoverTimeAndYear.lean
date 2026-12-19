import VerifiedTalmud.Catalog
/-! 9b:1–2. Time and year passed. Each. -/
namespace Talmud.PassoverTimeAndYear
open Catalog

def paragraph1 : List String := ["חד", "לעיברה", "זמנו", "ועיברה", "שנתו", "וחד", "לעיברה", "זמנו", "ולא", "שנתו", "וחד", "ללא", "עיברה", "לא", "זמנו", "ולא", "שנתו"]
def paragraph2 : List String := ["וצריכי", "דאי", "כתב", "רחמנא", "חד", "הוה", "אמינא", "היכא", "דעיברה", "שנתו", "וזמנו", "דאידחי", "מפסח", "לגמרי", "אבל", "עיברה", "זמנו", "ולא", "שנתו", "דחזי", "לפסח", "שני", "אימא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev verses4621 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["חד", "לעיברה", "זמנו", "ועיברה", "שנתו"]) ∧
    (verses4621 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 1 = ["וצריכי"]) ∧
    (verses4621 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassoverTimeAndYear
