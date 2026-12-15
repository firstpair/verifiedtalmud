import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:11. The first flag marks an object within three handbreadths, the second that it came to rest on something. Even within three handbreadths, the Rabbis require it to rest on something for liability. Plain Ravina is taken as ravina-(i). The flags are as above. Mareimar taught Rava’s ruling: an object that has not come to rest brings no liability wherever it is. -/
namespace Talmud.MareimarTaughtTheRestRule
open Catalog

def words : List String := ["אמר", "רבא", "תוך", "ג'", "לרבנן", "צריך", "הנחה", "על", "גבי", "משהו", "יתיב", "מרימר", "וקאמר", "לה", "להא", "שמעתא", "אמר", "ליה", "רבינא", "למרימר"]

abbrev liableRabbis (withinThree rests : Bool) : Bool := rests

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «mareimar» then decide ((words.drop 10).take 2 = ["יתיב", "מרימר"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 3 = ["אמר", "ליה", "רבינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 8 = ["תוך", "ג'", "לרבנן", "צריך", "הנחה", "על", "גבי", "משהו"]) ∧
    (liableRabbis true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 6 = ["יתיב", "מרימר", "וקאמר", "לה", "להא", "שמעתא"]) ∧
    (liableRabbis w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MareimarTaughtTheRestRule
