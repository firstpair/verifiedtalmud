import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:12–13. The flag records Rav Huna’s demonstration of the finger snap. The request names a single act. -/
namespace Talmud.FingerSnapInTheSchool
open Catalog

def paragraph12 : List String := ["גמ׳", "מאי", "צרדא", "אמר", "רב", "יהודה", "צרתה", "דדא", "מאי", "היא", "גודל", "מחוי", "רב", "הונא", "ואזל", "קלא", "בכולי", "בי", "רב"]
def paragraph13 : List String := ["ואומרים", "לו", "אישי", "כ\"ג", "הפג", "אחת", "על", "הרצפה", "וכו'", "אמר", "רב", "יצחק", "על", "חדת", "מאי", "היא", "אמרי", "ליה", "אחוי", "קידה"]

def words : List String := paragraph12 ++ paragraph13
abbrev heard (snapped : Bool) := snapped

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph13.drop 10).take 2 = ["רב", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 11).take 8 = ["מחוי", "רב", "הונא", "ואזל", "קלא", "בכולי", "בי", "רב"]) ∧
    (heard s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 23).take 4 = ["הפג", "אחת", "על", "הרצפה"]) ∧
    (n = 1 → n ≤ 1 ∧ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FingerSnapInTheSchool
