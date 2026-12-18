import VerifiedTalmud.Catalog
/-! 48b:1. The flag says whether the baraita follows Rabbi Shimon. It follows Rabbi Shimon. -/
namespace Talmud.ReishLakishFollowsRabbiShimon
open Catalog

def words : List String := ["אלא", "קשיא", "לריש", "לקיש", "אמר", "לך", "ריש", "לקיש", "הא", "מני", "ר'", "שמעון", "היא:"]

abbrev difficult2730 (shimon : Bool) : Bool := !shimon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["לריש", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["ר'", "שמעון", "היא:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אלא", "קשיא", "לריש", "לקיש"]) ∧
    (difficult2730 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 9 = ["אמר", "לך", "ריש", "לקיש", "הא", "מני", "ר'", "שמעון", "היא:"]) ∧
    (difficult2730 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReishLakishFollowsRabbiShimon
