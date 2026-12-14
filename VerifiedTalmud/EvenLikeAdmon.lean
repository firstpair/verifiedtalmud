import VerifiedTalmud.Catalog
/-! 37b:27–28. Record the alignment stated in the line. Rabbi Abba answers that his statement holds even according to Admon, whose ruling rested on a dilemma argument. -/
namespace Talmud.EvenLikeAdmon
open Catalog

def paragraph27 : List String := ["ור'", "ירמיה", "דאמר", "כאדמון"]
def paragraph28 : List String := ["אמר", "לך", "ר'", "אבא", "אנא", "דאמרי", "אפילו", "כאדמון", "עד", "כאן", "לא", "קאמר", "אדמון", "התם", "אלא", "משום", "דא\"ל", "ממה", "נפשך"]

def words : List String := paragraph27 ++ paragraph28
abbrev accordsWith (p : Person) : Option Person := if p = «rabbi-yirmeyah» then some «admon» else if p = «rabbi-abba» then some «admon» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «admon» then decide ((words.drop 3).take 1 = ["כאדמון"]) else
  if p = «rabbi-abba» then decide ((words.drop 7).take 1 = ["אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «admon» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 3 = ["ירמיה", "דאמר", "כאדמון"]) ∧
    (accordsWith «rabbi-yirmeyah» = some «admon») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «admon» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 8).take 4 = ["אנא", "דאמרי", "אפילו", "כאדמון"]) ∧
    (accordsWith «rabbi-abba» = some «admon» ∧ accordsWith «rabbi-abba» = accordsWith «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenLikeAdmon
