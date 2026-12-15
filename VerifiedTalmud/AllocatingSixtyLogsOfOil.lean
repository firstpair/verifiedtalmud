import VerifiedTalmud.Catalog
/-! 106b:7. Use the Rabbis’ one log per tenth rule. The two parts represent the possible obligation and the balance. Measure the remainder in whole logs after the first allocation. -/
namespace Talmud.AllocatingSixtyLogsOfOil
open Catalog

def words : List String := ["רבנן", "סברי", "[כרבנן]", "דאמרי", "שישים", "לוג", "וכל", "חד", "וחד", "עשרון", "לוגה", "קא", "שקיל"]

abbrev oil (tenths : Nat) := tenths * 1

theorem textualCase (a b : Nat) :
    ((words.drop 3).take 10 = ["דאמרי", "שישים", "לוג", "וכל", "חד", "וחד", "עשרון", "לוגה", "קא", "שקיל"]) ∧
    (oil a + oil b = 60 ↔ a + b = 60) := by
  refine ⟨by decide, ?_⟩
  unfold oil
  omega

theorem consequence (n : Nat) :
    ((words.drop 6).take 7 = ["וכל", "חד", "וחד", "עשרון", "לוגה", "קא", "שקיל"]) ∧
    (n ≤ 60 → oil n + oil (60 - n) = 60) := by
  refine ⟨by decide, ?_⟩
  unfold oil
  omega

end Talmud.AllocatingSixtyLogsOfOil
