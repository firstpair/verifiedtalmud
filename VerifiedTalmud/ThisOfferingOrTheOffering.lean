import VerifiedTalmud.Catalog
/-! 13b:1–2. The flag marks the single word hakorban, which is taken as an oath by the life of the offering. Rabbi Abba rereads the words as making the food an offering. The first flag is false for Rabbi Meir. -/
namespace Talmud.ThisOfferingOrTheOffering
open Catalog

def paragraph1 : List String := ["לא", "קשיא", "הא", "דאמר", "הא", "קרבן", "והא", "דאמר", "הקרבן", "מאי", "טעמא", "חיי", "קרבן", "קאמר"]
def paragraph2 : List String := ["קתני", "לקרבן", "לא", "אוכל", "לך", "רבי", "מאיר", "אוסר", "והא", "לית", "ליה", "לרבי", "מאיר", "מכלל", "לאו", "אתה", "שומע", "הן", "אמר", "רבי", "אבא", "נעשה", "כאומר", "לקרבן", "יהא", "לפיכך", "לא", "אוכל", "לך"]

def words : List String := paragraph1 ++ paragraph2
abbrev vowTakes (oneWord : Bool) := !oneWord
abbrev forbidden (infersYesFromNo readAsOffering : Bool) := infersYesFromNo || readAsOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 3 = ["רבי", "מאיר", "אוסר"]) else
  if p = «rabbi-abba» then decide ((words.drop 33).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 11).take 3 = ["חיי", "קרבן", "קאמר"]) ∧
    (vowTakes w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 35).take 8 = ["נעשה", "כאומר", "לקרבן", "יהא", "לפיכך", "לא", "אוכל", "לך"]) ∧
    (forbidden false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThisOfferingOrTheOffering
