import VerifiedTalmud.Catalog
/-! 69a:3–6. The first flag marks a fetus that put its hand out and the second a courtyard wall counting as its partition. Abaye answers Rav Ḥananya (who has no catalog entry and is left unnamed) that the mother is the fetus’s partition, as for lesser offerings in Jerusalem. The flags mark the first sign cut, the second sign cut, and a limb put out between them, as in Ilfa’s question. Rava argues a fortiori: since the signs combine to permit eating, they combine to purify. -/
namespace Talmud.FetusPutsOutItsLimb
open Catalog

def paragraph3 : List String := ["בעי", "רב", "חנניא", "הוציא", "עובר", "את", "ידו", "בעזרה", "מהו", "מגו", "דהוי", "מחיצה", "לגבי", "קדשים", "הוי", "נמי", "לגבי", "דהאי", "או", "דלמא", "לגבי", "דהאי", "לאו", "מחיצה", "היא", "דמחיצת", "עובר", "אמו", "היא"]
def paragraph4 : List String := ["אמר", "ליה", "אביי", "ותבעי", "לך", "קדשים", "קלים", "בירושלים", "קדשים", "קלים", "בירושלים", "מאי", "טעמא", "לא", "קא", "מיבעיא", "לך", "דמחיצת", "עובר", "אמו", "הוא", "הכא", "נמי", "מחיצת", "עובר", "אמו", "הוא"]
def paragraph5 : List String := ["בעי", "אילפא", "הוציא", "עובר", "את", "ידו", "בין", "סימן", "לסימן", "מהו"]
def paragraph6 : List String := ["מי", "מצטרף", "סימן", "ראשון", "לסימן", "שני", "לטהריה", "מידי", "נבלה", "או", "לא", "אמר", "רבא", "ק\"ו", "אם", "הועיל", "לו", "סימן", "ראשון", "לסימן", "שני", "להתירו", "באכילה", "לא", "יועיל", "לו", "לטהריה", "מידי", "נבלה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev limbOutside (handOut courtyardCountsForFetus : Bool) := handOut && !courtyardCountsForFetus
abbrev purifies (firstSign secondSign limbOut : Bool) := firstSign && secondSign

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 29).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «ilfa» then decide ((words.drop 56).take 2 = ["בעי", "אילפא"]) else
  if p = «rava» then decide ((words.drop 75).take 4 = ["או", "לא", "אמר", "רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 4 = ["דמחיצת", "עובר", "אמו", "הוא"]) ∧
    (limbOutside true false = true ∧ limbOutside false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 80).take 9 = ["אם", "הועיל", "לו", "סימן", "ראשון", "לסימן", "שני", "להתירו", "באכילה"]) ∧
    (purifies true true l = true ∧ purifies true false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FetusPutsOutItsLimb
