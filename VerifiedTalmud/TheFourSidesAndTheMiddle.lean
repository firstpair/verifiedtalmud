import VerifiedTalmud.Catalog
/-! 39b:1. Four sides and the center are modeled as separate locations. This layout is the comparison proposed in the argument. The text offers appearance and the attendant’s trouble as two alternatives for the actual arrangement. -/
namespace Talmud.TheFourSidesAndTheMiddle
open Catalog

def words : List String := ["ארבע", "על", "ארבע", "רוחות", "הערוגה", "ואחת", "באמצע", "שפיר", "אלא", "הכא", "משום", "נוי", "ואי", "נמי", "משום", "טרחא", "דשמעא", "היא:"]

inductive Site where | north | south | east | west | center deriving DecidableEq
abbrev bed := [Site.north,.south,.east,.west,.center]
abbrev reasons := ["נוי","טרחא"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["ארבע", "על", "ארבע", "רוחות", "הערוגה", "ואחת", "באמצע"]) ∧
    (bed.length = 5 ∧ bed.Nodup ∧ bed.drop 4 = [.center]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["משום", "נוי", "ואי", "נמי", "משום", "טרחא", "דשמעא"]) ∧
    (reasons.length = 2 ∧ reasons.Nodup ∧ reasons.all (fun r => words.contains r) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourSidesAndTheMiddle
