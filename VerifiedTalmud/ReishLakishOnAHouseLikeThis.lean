import VerifiedTalmud.Catalog
/-! 103a:12–14. Reish Lakish says: where he said the house he rents has such and such a length. The flag marks a house described “like this”. When Ravin came he reported that Reish Lakish speaks of “a house like this,” even one standing on the riverbank. -/
namespace Talmud.ReishLakishOnAHouseLikeThis
open Catalog

def paragraph12 : List String := ["אמר", "ריש", "לקיש", "דאמר", "ליה", "בית", "שאני", "משכיר", "לך", "מדת", "ארכו", "כך", "וכך"]
def paragraph13 : List String := ["אי", "הכי", "מאי", "למימרא"]
def paragraph14 : List String := ["אלא", "כי", "אתא", "רבין", "אמר", "ריש", "לקיש", "דאמר", "ליה", "בית", "כזה", "אני", "משכיר", "לך", "ואכתי", "מאי", "למימרא", "לא", "צריכא", "דקאי", "אגודא", "דנהרא", "מהו", "דתימא", "מאי", "כזה", "דקאי", "אגודא", "דנהרא", "קמ\"ל:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev bound (p : Person) (measured likeThis : Bool) : Bool := decide (p = «rabbi-shimon-b-lakish») && (measured || likeThis)
abbrev reportsFor (a b : Person) : Bool := decide (a = «ravin») && decide (b = «rabbi-shimon-b-lakish»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «ravin» then decide ((words.drop 18).take 3 = ["כי", "אתא", "רבין"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 3).take 10 = ["דאמר", "ליה", "בית", "שאני", "משכיר", "לך", "מדת", "ארכו", "כך", "וכך"]) ∧
    (bound «rabbi-shimon-b-lakish» true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 17).take 14 = ["אלא", "כי", "אתא", "רבין", "אמר", "ריש", "לקיש", "דאמר", "ליה", "בית", "כזה", "אני", "משכיר", "לך"]) ∧
    (reportsFor «ravin» «rabbi-shimon-b-lakish» = true ∧ bound «rabbi-shimon-b-lakish» false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReishLakishOnAHouseLikeThis
