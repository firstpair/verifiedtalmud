import VerifiedTalmud.Catalog
/-! 13b:1. Read with the list ending 13a. The first word completes that clause before the text changes material class. The text groups money with metal vessels and gives the Dead Sea as the destination for both. -/
namespace Talmud.TheTwoMaterialClassesOfDedicatedGoods
open Catalog

def words : List String := ["ירקבו", "מעות", "וכלי", "מתכות", "יוליכם", "לים", "המלח", "ואיזהו", "עיקור", "נועל", "דלת", "בפניה", "והיא", "מתה", "מאיליה"]

abbrev classes459 := (words.drop 1).take 3

theorem textualCase  :
    ((words.drop 0).take 1 = ["ירקבו"]) ∧
    (words.head? = some "ירקבו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["מעות", "וכלי", "מתכות", "יוליכם", "לים", "המלח"]) ∧
    (classes459 = ["מעות","וכלי","מתכות"] ∧ (words.drop 5).take 2 = ["לים","המלח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoMaterialClassesOfDedicatedGoods
