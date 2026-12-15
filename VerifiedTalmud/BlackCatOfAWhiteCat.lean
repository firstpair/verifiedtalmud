import VerifiedTalmud.Catalog
/-! 80b:8. The first flag says its parent was white, the second that its grandparent was white. Ravina’s dilemma concerned a black cat of a white cat of a black cat, a case Rav’s incident did not settle. Same flags. Rav’s incident was a black cat of a white cat of a white cat. -/
namespace Talmud.BlackCatOfAWhiteCat
open Catalog

def words : List String := ["דבעי", "רבינא", "אוכמא", "בר", "חיורא", "מהו", "כי", "קמבעיא", "ליה", "לרבינא", "באוכמא", "בר", "חיורא", "בר", "אוכמא", "מעשה", "דרב", "באוכמא", "בר", "חיורא", "בר", "חיורא", "הוה"]

abbrev settled (parentWhite grandparentWhite : Bool) : Bool := parentWhite && grandparentWhite

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav» then decide ((words.drop 16).take 1 = ["דרב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["באוכמא", "בר", "חיורא", "בר", "אוכמא"]) ∧
    (settled p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 8 = ["מעשה", "דרב", "באוכמא", "בר", "חיורא", "בר", "חיורא", "הוה"]) ∧
    (settled true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BlackCatOfAWhiteCat
