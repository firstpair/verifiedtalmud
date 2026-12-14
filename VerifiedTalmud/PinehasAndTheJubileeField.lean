import VerifiedTalmud.Catalog
/-! 112a:7–8. Perhaps a husband does not inherit and Pinehas bought the land where he buried his father; the flags mark purchase and inheritance. A bought field returns at the Jubilee, and the righteous man would be buried in a grave not his own. -/
namespace Talmud.PinehasAndTheJubileeField
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ממאי", "דלמא", "לעולם", "אימא", "לך", "בעל", "לא", "ירית", "וקראי", "בסבת", "הבן", "כדשנינן", "ויאיר", "דזבין", "מיזבן", "ופנחס", "נמי", "דזבין", "מיזבן"]
def paragraph8 : List String := ["א\"ל", "פנחס", "דזבין", "מיזבן", "לא", "מצית", "אמרת", "דאם", "כן", "נמצאת", "שדה", "חוזרת", "ביובל", "ונמצא", "צדיק", "קבור", "בקבר", "שאינו", "שלו"]

def words : List String := paragraph7 ++ paragraph8
abbrev returnsAtJubilee (purchased inherited : Bool) : Bool := purchased && !inherited

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  if p = «pinchas» then decide ((words.drop 25).take 2 = ["פנחס", "דזבין"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 20).take 4 = ["ופנחס", "נמי", "דזבין", "מיזבן"]) ∧
    (returnsAtJubilee true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 33).take 4 = ["נמצאת", "שדה", "חוזרת", "ביובל"]) ∧
    (returnsAtJubilee true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PinehasAndTheJubileeField
