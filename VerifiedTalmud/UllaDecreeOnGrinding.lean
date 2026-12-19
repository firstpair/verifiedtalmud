import VerifiedTalmud.Catalog
/-! 53b:5–6. The flag says whether a person. A decree about grinding herbs. -/
namespace Talmud.UllaDecreeOnGrinding
open Catalog

def paragraph5 : List String := ["ת\"ש", "סכין", "ומפרכסין", "לאדם", "ואין", "סכין", "ומפרכסין", "לבהמה", "מאי", "לאו", "דאיכא", "מכה", "ומשום", "צער", "לא", "דגמר", "מכה", "ומשום", "תענוג"]
def paragraph6 : List String := ["ת\"ש", "בהמה", "שאחזה", "דם", "אין", "מעמידין", "אותה", "במים", "בשביל", "שתצטנן", "אדם", "שאחזו", "דם", "מעמידין", "אותו", "במים", "בשביל", "שיצטנן", "אמר", "עולא", "גזירה", "משום", "שחיקת", "סממנין"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted3683 (person : Bool) : Bool := person

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 37).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 7 = ["סכין", "ומפרכסין", "לאדם", "ואין", "סכין", "ומפרכסין", "לבהמה"]) ∧
    (permitted3683 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 39).take 4 = ["גזירה", "משום", "שחיקת", "סממנין"]) ∧
    (permitted3683 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaDecreeOnGrinding
