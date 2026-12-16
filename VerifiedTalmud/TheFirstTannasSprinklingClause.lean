import VerifiedTalmud.Catalog
/-! 134b:7. The repeated negatives cover a cup, a bowl and finally a vessel in general. The final three tokens explicitly return to the first tanna after the contrast with the hand. -/
namespace Talmud.TheFirstTannasSprinklingClause
open Catalog

def words : List String := ["וכשהן", "מזלפין", "אין", "מזלפין", "לא", "בכוס", "ולא", "בקערה", "ולא", "בכלי", "אלא", "ביד", "אתאן", "לתנא", "קמא"]

abbrev vessels261 := (words.drop 4).take 6
abbrev attribution261 := words.drop 12

theorem textualCase  :
    ((words.drop 4).take 6 = ["לא", "בכוס", "ולא", "בקערה", "ולא", "בכלי"]) ∧
    (vessels261 = ["לא","בכוס","ולא","בקערה","ולא","בכלי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["אלא", "ביד", "אתאן", "לתנא", "קמא"]) ∧
    (attribution261 = ["אתאן","לתנא","קמא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirstTannasSprinklingClause
