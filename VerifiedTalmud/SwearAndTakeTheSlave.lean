import VerifiedTalmud.Catalog
/-! 128a:1. The flag says whether the claimant swore. He cannot retract. -/
namespace Talmud.SwearAndTakeTheSlave
open Catalog

def words : List String := ["אתה", "נתתו", "לי", "במתנה", "רצונך", "השבע", "וטול", "ונשבע", "אינו", "יכול", "לחזור", "בו"]

abbrev retract2906 (sworn : Bool) : Bool := !sworn

theorem textualCase  :
    ((words.drop 4).take 3 = ["רצונך", "השבע", "וטול"]) ∧
    (retract2906 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["ונשבע", "אינו", "יכול", "לחזור", "בו"]) ∧
    (retract2906 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwearAndTakeTheSlave
