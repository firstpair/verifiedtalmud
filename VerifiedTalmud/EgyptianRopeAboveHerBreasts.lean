import VerifiedTalmud.Catalog
/-! 8b:6–7. If the rope only keeps her clothes from falling, a small band suffices; if it answers the comely band she wore, the Egyptian rope is indispensable. The flags mark the two reasons. The baraita gives the reason: tied above her breasts so that her clothes do not fall. The flags mark the place above the breasts and the rope. -/
namespace Talmud.EgyptianRopeAboveHerBreasts
open Catalog

def paragraph6 : List String := ["ואחר", "כך", "מביא", "חבל", "וכו'", "בעא", "מיניה", "רבי", "אבא", "מרב", "הונא", "חבל", "המצרי", "מהו", "שיעכב", "בסוטה", "משום", "שלא", "ישמטו", "בגדיה", "מעליה", "הוא", "ובצלצול", "קטן", "נמי", "סגי", "או", "דילמא", "משום", "דאמר", "מר", "היא", "חגרה", "לו", "בצלצול", "לפיכך", "כהן", "מביא", "חבל", "המצרי", "וקושר", "לה", "למעלה", "מדדיה", "מעכב"]
def paragraph7 : List String := ["א\"ל", "תניתוה", "ואח\"כ", "מביא", "חבל", "המצרי", "וקושרו", "לה", "למעלה", "מדדיה", "כדי", "שלא", "ישמטו", "בגדיה", "מעליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev anyBandSuffices (forClothes forMeasure : Bool) := forClothes && !forMeasure
abbrev tiedAbove (aboveBreasts rope : Bool) := aboveBreasts && rope

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 5).take 6 = ["בעא", "מיניה", "רבי", "אבא", "מרב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 4 = ["אבא", "מרב", "הונא", "חבל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 16).take 10 = ["משום", "שלא", "ישמטו", "בגדיה", "מעליה", "הוא", "ובצלצול", "קטן", "נמי", "סגי"]) ∧
    (anyBandSuffices true false = true ∧ anyBandSuffices c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 51).take 9 = ["וקושרו", "לה", "למעלה", "מדדיה", "כדי", "שלא", "ישמטו", "בגדיה", "מעליה"]) ∧
    (tiedAbove true r = r ∧ tiedAbove false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EgyptianRopeAboveHerBreasts
