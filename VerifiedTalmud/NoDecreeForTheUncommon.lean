import VerifiedTalmud.Catalog
/-! 63b:14–15. The first flag marks a common occurrence, the second a risk of error; an uncommon case gets no decree. The speaker, Abaye in the English, is not named in the Hebrew. To Rava, who answers in the next paragraph; a common case with a risk of error would be decreed. -/
namespace Talmud.NoDecreeForTheUncommon
open Catalog

def paragraph14 : List String := ["אמר", "להו", "כל", "בטולי", "רשותייהו", "גבי", "חד", "מילתא", "דלא", "שכיחא", "היא", "ומילתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן"]
def paragraph15 : List String := ["אזל", "רב", "הונא", "בריה", "דרב", "יהושע", "אמרה", "לשמעתא", "קמיה", "דרבא", "אמר", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev decreed (common riskOfError : Bool) := common && riskOfError

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 19).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["דרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["ומילתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן"]) ∧
    (decreed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["אמרה", "לשמעתא", "קמיה", "דרבא"]) ∧
    (decreed true true = true ∧ decreed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDecreeForTheUncommon
