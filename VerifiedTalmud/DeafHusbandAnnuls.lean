import VerifiedTalmud.Catalog
/-! 73a:1–2. Occupied. Asked. -/
namespace Talmud.DeafHusbandAnnuls
open Catalog

def paragraph1 : List String := ["הכא", "נמי", "דאמר", "ליה", "לכי", "שמענא", "מיפר", "לה", "לכי", "שמע", "ליפר", "לה", "הוא", "סבר", "דלמא", "מטרידנא"]
def paragraph2 : List String := ["בעי", "רמי", "בר", "חמא", "חרש", "מהו", "שיפר", "לאשתו", "אם", "תמצא", "לומר", "בעל", "מיפר", "בלא", "שמיעה", "משום", "דבר", "מישמע", "הוא", "אבל", "חרש", "דלאו", "בר", "מישמע", "הוא", "היינו", "דר'", "זירא"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked5539 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 17).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 12).take 4 = ["הוא", "סבר", "דלמא", "מטרידנא"]) ∧
    (asked5539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 20).take 4 = ["חרש", "מהו", "שיפר", "לאשתו"]) ∧
    (asked5539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafHusbandAnnuls
