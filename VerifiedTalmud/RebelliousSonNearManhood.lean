import VerifiedTalmud.Catalog
/-! 68b:5–6. Rav Yehuda cites Rav for the reading that the son must be close to a man’s strength, neither a minor nor a grown man. The upper limit is physical maturity, which Rabbi Ḥiyya and Rav Dimi define more closely. -/
namespace Talmud.RebelliousSonNearManhood
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "וכי", "יהיה", "לאיש", "בן", "בן", "הסמוך", "לגבורתו", "של", "איש:"]
def paragraph6 : List String := ["ועד", "שיקיף", "זקן", "התחתון", "כו':", "תני", "רבי", "חייא", "עד", "שיקיף", "עטרה", "כי", "אתא", "רב", "דימי", "אמר", "הקפת", "גיד", "ולא", "הקפת", "ביצים"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (minor grownMan : Bool) := !minor && !grownMan

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "דאמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 22).take 2 = ["רבי", "חייא"]) else
  if p = «rav-dimi» then decide ((words.drop 29).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 11).take 5 = ["בן", "הסמוך", "לגבורתו", "של", "איש:"]) ∧
    (liable true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 16).take 4 = ["ועד", "שיקיף", "זקן", "התחתון"]) ∧
    (liable false g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RebelliousSonNearManhood
