import VerifiedTalmud.Catalog
/-! 25a:9. Five roles. Limbs to the ramp. -/
namespace Talmud.SecondLotteryRoles
open Catalog

def words : List String := ["מתני׳", "הפייס", "השני", "מי", "שוחט", "מי", "זורק", "מי", "מדשן", "מזבח", "הפנימי", "ומי", "מדשן", "את", "המנורה", "ומי", "מעלה", "אברים", "לכבש"]

abbrev roles3123 : List String := ["slaughter","sprinkle","inner altar ashes","candelabrum","limbs to ramp"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["מתני׳", "הפייס", "השני", "מי", "שוחט", "מי", "זורק"]) ∧
    (roles3123.take 2 = ["slaughter","sprinkle"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["ומי", "מעלה", "אברים", "לכבש"]) ∧
    (roles3123.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondLotteryRoles
