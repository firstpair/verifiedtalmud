import VerifiedTalmud.Catalog
/-! 26a:17–18. The first flag says only God knows of the sin; the second that it is not bloodshed. Abaye says the killer knows; Rava cites the verse that the land is not atoned for the blood shed on it. Either fact defeats the atonement. He reads forgive your people Israel as an atonement fit for those who left Egypt, so the heifer is brought whatever Yom Kippur did. -/
namespace Talmud.YomKippurAndTheBrokenNeckedHeifer
open Catalog

def paragraph17 : List String := ["אלא", "מעתה", "עגלה", "ערופה", "שעבר", "עליה", "יוה\"כ", "וכו'", "אמר", "אביי", "הורג", "מכיר", "רבא", "אמר", "אמר", "קרא", "(במדבר", "לה,", "לד)", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שפך", "בה", "וגו"]
def paragraph18 : List String := ["רב", "פפא", "אמר", "אמר", "קרא", "(דברים", "כא,", "ח)", "כפר", "לעמך", "ישראל", "וגו", "ראויה", "כפרה", "זו", "שתכפר", "על", "יוצאי", "מצרים"]

def words : List String := paragraph17 ++ paragraph18
abbrev yomKippurAtones (onlyGodKnows notBloodshed : Bool) := onlyGodKnows && notBloodshed
abbrev heiferStillBrought (yomKippurAtoned heiferForAll : Bool) := !yomKippurAtoned || heiferForAll

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 3 = ["אמר", "אביי", "הורג"]) else
  if p = «rava» then decide ((words.drop 12).take 4 = ["רבא", "אמר", "אמר", "קרא"]) else
  if p = «rav-pappa» then decide ((words.drop 27).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (k b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 2 = ["הורג", "מכיר"]) ∧
    (yomKippurAtones false b = false ∧ yomKippurAtones k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 39).take 7 = ["ראויה", "כפרה", "זו", "שתכפר", "על", "יוצאי", "מצרים"]) ∧
    (heiferStillBrought y true = true ∧ heiferStillBrought true false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YomKippurAndTheBrokenNeckedHeifer
