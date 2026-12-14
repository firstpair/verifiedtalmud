import VerifiedTalmud.Catalog
/-! 142b:7–10. The first flag marks Beit Shammai’s view, the second that the waste exceeds the food. Beit Shammai pick out the food piece by piece; Beit Hillel let one sort in the usual way. Rabban Shimon ben Gamliel is taken to be the second of that name, the Tanna of the Usha generation. With the flags as above: Rabban Shimon ben Gamliel limits the dispute to food exceeding the waste; where the waste is greater, all agree one picks out the food. The stone on the barrel is treated as such waste, since the wine cannot be taken without removing it. -/
namespace Talmud.SelectingLegumesOnAFestival
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "רשב\"ג", "היא", "דתנן", "הבורר", "קטנית", "ביו\"ט", "ב\"ש", "אומרים", "בורר", "אוכל", "ואוכל", "וב\"ה", "אומרים", "בורר", "כדרכו", "בחיקו", "ובתמחוי"]
def paragraph8 : List String := ["ותניא", "אמר", "רשב\"ג", "במה", "דברים", "אמורים", "שהאוכל", "מרובה", "על", "הפסולת", "אבל", "פסולת", "מרובה", "על", "האוכל", "דברי", "הכל", "בורר", "אוכל"]
def paragraph9 : List String := ["והא", "הכא", "דכי", "אוכל", "מרובה", "על", "הפסולת", "דמי"]
def paragraph10 : List String := ["הכא", "נמי", "כיון", "דאי", "בעי", "למישקל", "לא", "משתקיל", "ליה", "יין", "עד", "דשקיל", "לה", "לאבן", "כפסולת", "מרובה", "על", "האוכל", "דמי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev selectFoodOnly (beitShammai wasteMore : Bool) := beitShammai || wasteMore

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 2 = ["רשב\"ג", "היא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 4 = ["בורר", "כדרכו", "בחיקו", "ובתמחוי"]) ∧
    (selectFoodOnly true w = true ∧ selectFoodOnly false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 36).take 8 = ["פסולת", "מרובה", "על", "האוכל", "דברי", "הכל", "בורר", "אוכל"]) ∧
    (selectFoodOnly b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SelectingLegumesOnAFestival
