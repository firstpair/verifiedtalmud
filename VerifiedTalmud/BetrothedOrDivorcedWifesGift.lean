import VerifiedTalmud.Catalog
/-! 132a:5–6. The first flag marks that a promissory note emerged against him, the second a gift to his wife. She loses it because the note emerged; otherwise she would acquire it. The first flag marks a betrothed wife, the second a divorced one. Rav Avira applies it to all the cases; Ravina limits it to a betrothed wife and a divorced wife. Plain Ravina is entered as ravina-(i). -/
namespace Talmud.BetrothedOrDivorcedWifesGift
open Catalog

def paragraph5 : List String := ["טעמא", "דיצא", "עליו", "שטר", "חוב", "הא", "לא", "יצא", "עליו", "שטר", "חוב", "קניא", "ובמאי", "אילימא", "בשכ\"מ", "והא", "אמרת", "לא", "עשאה", "אלא", "אפוטרופוס", "אלא", "לאו", "בבריא"]
def paragraph6 : List String := ["לעולם", "בשכיב", "מרע", "ורב", "עוירא", "מוקי", "לה", "בכולהו", "רבינא", "מוקי", "לה", "באשתו", "ארוסה", "ואשתו", "גרושה"]

def words : List String := paragraph5 ++ paragraph6
abbrev losesGift (noteEmerged giftToWife : Bool) : Bool := noteEmerged && giftToWife
abbrev ravinaCase (betrothed divorced : Bool) : Bool := betrothed || divorced

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 27).take 2 = ["ורב", "עוירא"]) else
  if p = «ravina-(i)» then decide ((words.drop 32).take 1 = ["רבינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-avira» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 5 = ["טעמא", "דיצא", "עליו", "שטר", "חוב"]) ∧
    (losesGift true g = g ∧ losesGift false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-avira» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 32).take 7 = ["רבינא", "מוקי", "לה", "באשתו", "ארוסה", "ואשתו", "גרושה"]) ∧
    (ravinaCase true d = true ∧ ravinaCase false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BetrothedOrDivorcedWifesGift
