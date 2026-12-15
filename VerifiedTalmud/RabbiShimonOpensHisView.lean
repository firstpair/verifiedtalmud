import VerifiedTalmud.Catalog
/-! 46b:16. The clause is Rabbi Shimon’s; a Tanna of the mishna, identified as Rabbi Shimon bar Yoḥai. The clause introduces Rabbi Shimon’s own ruling; the next paragraph gives its content. The first flag marks a verb of saying, the second that a named speaker follows. -/
namespace Talmud.RabbiShimonOpensHisView
open Catalog

def words : List String := ["רבי", "שמעון", "אומר"]

abbrev speaker : Person := «shimon-bar-yochai»
abbrev opensView (says named : Bool) : Bool := says && named

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["רבי", "שמעון"]) ∧
    (speaker = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 1 = ["אומר"]) ∧
    (opensView true true = true ∧ opensView s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiShimonOpensHisView
