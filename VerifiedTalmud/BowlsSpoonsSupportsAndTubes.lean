import VerifiedTalmud.Catalog
/-! 97a:5–6. Rav Ketina derives the four golden supports from “and you shall make its bowls, and its spoons, and its jars, and its tubes”; the verse names four kinds of vessels for the table. Bowls are the molds, spoons the frankincense cups, jars the supports, and tubes the hollow rods that cover the bread; the third of the four is the supports. -/
namespace Talmud.BowlsSpoonsSupportsAndTubes
open Catalog

def paragraph5 : List String := ["ארבע", "סניפין", "של", "זהב", "היו", "שם", "[וכו']:", "מנא", "הני", "מילי", "אמר", "רב", "קטינא", "אמר", "קרא", "(שמות", "כה,", "כט)", "ועשית", "קערותיו", "וכפותיו", "וקשותיו", "ומנקיותיו"]
def paragraph6 : List String := ["קערותיו", "אלו", "דפוסין", "כפותיו", "אלו", "בזיכין", "קשותיו", "אלו", "סניפין", "ומנקיותיו", "אלו", "קנים", "אשר", "יסך", "בהן", "שמסככין", "בהן", "את", "הלחם"]

def words : List String := paragraph5 ++ paragraph6
abbrev vessels : List String := ["molds", "spoons", "supports", "tubes"]
abbrev fromVerse (p : Person) : Bool := decide (p = «rav-ketina») && decide (vessels.length = 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 11).take 2 = ["רב", "קטינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ketina» = true ∧
     (words.drop 18).take 5 = ["ועשית", "קערותיו", "וכפותיו", "וקשותיו", "ומנקיותיו"]) ∧
    (fromVerse «rav-ketina» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ketina» = true ∧
     (words.drop 29).take 3 = ["קשותיו", "אלו", "סניפין"]) ∧
    (vessels.length = 4 ∧ vessels.getD 2 "" = "supports") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BowlsSpoonsSupportsAndTubes
