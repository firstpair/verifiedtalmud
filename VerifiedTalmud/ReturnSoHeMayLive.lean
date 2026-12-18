import VerifiedTalmud.Catalog
/-! 62a:1. The flag says whether interest was taken. Return it so he may live. -/
namespace Talmud.ReturnSoHeMayLive
open Catalog

def words : List String := ["(ויקרא", "כה,", "לו)", "וחי", "אחיך", "עמך", "אהדר", "ליה", "כי", "היכי", "דניחי"]

abbrev returns2948 (interest : Bool) : Bool := interest

theorem textualCase  :
    ((words.drop 3).take 3 = ["וחי", "אחיך", "עמך"]) ∧
    (returns2948 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["אהדר", "ליה", "כי", "היכי", "דניחי"]) ∧
    (returns2948 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnSoHeMayLive
