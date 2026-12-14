import VerifiedTalmud.Catalog
/-! 101a:6–7. The first flag marks a more inclusive prohibition, the second a more severe one; for this tanna an inclusive one does not take effect on an existing prohibition, but a more severe one does. The first flag marks sacred food, the second an impure eater; whether the food was impure or pure, an impure person who eats it is liable. -/
namespace Talmud.YoseHaGeliliAndInclusiveProhibition
open Catalog

def paragraph6 : List String := ["ומאן", "האי", "תנא", "דבאיסור", "כולל", "איסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "כולל", "באיסור", "חמור", "אית", "ליה"]
def paragraph7 : List String := ["אמר", "רבא", "רבי", "יוסי", "הגלילי", "היא", "דתנן", "טמא", "שאכל", "קדש", "בין", "קדש", "טמא", "בין", "קדש", "טהור", "חייב"]

def words : List String := paragraph6 ++ paragraph7
abbrev takesEffect (inclusive moreSevere : Bool) := !inclusive || moreSevere
abbrev impureEaterLiable (sacredFood eaterImpure : Bool) := sacredFood && eaterImpure

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 3 = ["אמר", "רבא", "רבי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 19).take 4 = ["רבי", "יוסי", "הגלילי", "היא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 8 = ["דבאיסור", "כולל", "איסור", "חל", "על", "איסור", "לית", "ליה"]) ∧
    (takesEffect true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 24).take 10 = ["טמא", "שאכל", "קדש", "בין", "קדש", "טמא", "בין", "קדש", "טהור", "חייב"]) ∧
    (impureEaterLiable true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YoseHaGeliliAndInclusiveProhibition
