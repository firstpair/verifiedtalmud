import VerifiedTalmud.Catalog
/-! 32a:9–10. The outward leaves cannot be bound together. Even if they can be separate, that feature alone does not suffice. The trunk is already one and cannot separate. With unity fixed, the test still requires potential separation. -/
namespace Talmud.TwoLimitsOnBindingThePalm
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "ממאי", "דהאי", "כפות", "תמרים", "דלולבא", "הוא", "אימא", "חרותא", "בעינא", "כפות", "וליכא"]
def paragraph10 : List String := ["ואימא", "אופתא", "כפות", "מכלל", "דאיכא", "פרוד", "והאי", "כפות", "ועומד", "לעולם"]

def words : List String := paragraph9 ++ paragraph10
abbrev fits1366 (bindable separable : Bool) := bindable && separable

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["אימא", "חרותא", "בעינא", "כפות", "וליכא"]) ∧
    (fits1366 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 8 = ["כפות", "מכלל", "דאיכא", "פרוד", "והאי", "כפות", "ועומד", "לעולם"]) ∧
    (fits1366 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoLimitsOnBindingThePalm
