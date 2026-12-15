import VerifiedTalmud.Catalog
/-! 93a:1. The speaker sends an angel ahead of the addressee. Check the roles in their source order. The verse ends by describing protection on the way. The purpose is not itself a report of the journey’s outcome. -/
namespace Talmud.AProtectiveMissionAlongTheWay
open Catalog

def words : List String := ["(שמות", "כג,", "כ)", "הנה", "אנכי", "שולח", "מלאך", "לפניך", "לשמרך", "בדרך"]

abbrev mission75 := words.drop 3

theorem textualCase  :
    ((words.drop 3).take 5 = ["הנה", "אנכי", "שולח", "מלאך", "לפניך"]) ∧
    (mission75.take 5 = ["הנה","אנכי","שולח","מלאך","לפניך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["מלאך", "לפניך", "לשמרך", "בדרך"]) ∧
    (mission75.drop 5 = ["לשמרך","בדרך"] ∧ words.count "מלאך" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AProtectiveMissionAlongTheWay
