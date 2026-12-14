import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97a:4–5. A true flag selects the first version of the story of the borrowed cat. Rav Mordekhai transmits the ruling to Rav Ashi. In the wording here, the second version cites Avimi of Hagronya without a further source. The ruling is the same in both. -/
namespace Talmud.CatKilledByMice
open Catalog

def paragraph4 : List String := ["ההוא", "גברא", "דשאיל", "שונרא", "מחבריה", "חבור", "עליה", "עכברי", "וקטלוהו", "יתיב", "רב", "אשי", "וקמיבעיא", "ליה", "כי", "האי", "גוונא", "מאי", "כי", "מתה", "מחמת", "מלאכה", "דמי", "או", "לא", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא", "גברא", "דנשי", "קטלוהו", "לא", "דינא", "ולא", "דיינא"]
def paragraph5 : List String := ["איכא", "דאמרי", "אכיל", "עכברי", "טובא", "וחביל", "ומית", "יתיב", "רב", "אשי", "וקא", "מעיין", "בה", "כהאי", "גוונא", "מאי", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמר", "אבימי", "מהגרוניא", "גברא", "דנשי", "קטלוהו", "לא", "דינא", "ולא", "דיינא"]

def words : List String := paragraph4 ++ paragraph5
abbrev source (first : Bool) : Option Person := if first then some «rava» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 11).take 1 = ["אשי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 28).take 1 = ["מרדכי"]) else
  if p = «avimi-of-hagronya» then decide ((words.drop 33).take 2 = ["אבימי", "מהגרוניא"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 6 = ["הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא"]) ∧
    (source true = some «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 5 = ["איכא", "דאמרי", "אכיל", "עכברי", "טובא"] ∧
     (words.drop 40).take 4 = ["לא", "דינא", "ולא", "דיינא"]) ∧
    (source false = none ∧ source true ≠ source false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CatKilledByMice
