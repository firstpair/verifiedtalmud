import VerifiedTalmud.Catalog
/-! 99a:12–14. Prices are in sela. The merchant sold at half price, so a robe bought for six would have been worth twelve. The first flag marks Rabbi Yehuda’s view, the second goods sold at a fixed price, such as legumes. There both misuse. -/
namespace Talmud.BadRobeBadInPrice
open Catalog

def paragraph12 : List String := ["אי", "הכי", "אימא", "סיפא", "רבי", "יהודה", "אומר", "אף", "בזה", "בעל", "הבית", "לא", "מעל", "מפני", "שיכול", "לומר", "חלוק", "גדול", "הייתי", "מבקש", "ואתה", "הבאת", "לי", "חלוק", "קטן", "ורע"]
def paragraph13 : List String := ["מאי", "רע", "רע", "בדמים", "דאמר", "ליה", "אי", "אייתית", "לי", "בשית", "כל", "שכן", "דהוה", "שוה", "תרתי", "סרי"]
def paragraph14 : List String := ["דיקא", "נמי", "דקתני", "מודה", "רבי", "יהודה", "בקטנית", "ששניהם", "מעלו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev robeWorth (paid : Nat) : Nat := 2 * paid
abbrev ownerMisuses (yehuda fixedPrice : Bool) : Bool := !yehuda || fixedPrice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 6 = ["כל", "שכן", "דהוה", "שוה", "תרתי", "סרי"]) ∧
    (robeWorth 6 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 6 = ["מודה", "רבי", "יהודה", "בקטנית", "ששניהם", "מעלו"]) ∧
    (ownerMisuses y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BadRobeBadInPrice
