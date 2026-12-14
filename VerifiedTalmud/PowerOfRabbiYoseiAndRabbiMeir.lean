import VerifiedTalmud.Catalog
/-! 35b:1. It shows the reach of Rabbi Yosei’s leniency: even an eiruv that may have burnt before nightfall remains valid in his view. The flag marks a doubt about the time. It shows the reach of Rabbi Meir’s stringency: a doubt about when it became impure invalidates the eiruv, while a certain eiruv holds. -/
namespace Talmud.PowerOfRabbiYoseiAndRabbiMeir
open Catalog

def words : List String := ["להודיעך", "כחו", "דרבי", "יוסי", "תנא", "תרומה", "ונטמאת", "להודיעך", "כחו", "דרבי", "מאיר"]

abbrev eruvHolds (sage : Person) (doubtful : Bool) : Bool := if sage = «rabbi-yose-b-chalafta» then true else !doubtful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["דרבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["להודיעך", "כחו", "דרבי", "יוסי"]) ∧
    (eruvHolds «rabbi-yose-b-chalafta» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["תנא", "תרומה", "ונטמאת"]) ∧
    (eruvHolds «rabbi-meir» true = false ∧ eruvHolds «rabbi-meir» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PowerOfRabbiYoseiAndRabbiMeir
