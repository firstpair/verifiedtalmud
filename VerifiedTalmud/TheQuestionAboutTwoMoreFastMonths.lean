import VerifiedTalmud.Catalog
import VerifiedTalmud.MessengersOfTheNewMoon
/-! 18a:17. Add both Tammuz and Tevet to the list at 18a:15–16. The increase is independent of whether Iyyar is included. Count each new month once. The question proposes both months without settling the practice. -/
namespace Talmud.TheQuestionAboutTwoMoreFastMonths
open Catalog

def words : List String := ["גמ׳", "וליפקו", "נמי", "אתמוז", "וטבת"]

abbrev months1703 := Talmud.MessengersOfTheNewMoon.months
abbrev proposed1703 (temple tammuz tevet : Bool) := months1703 temple + tammuz.toNat + tevet.toNat

theorem textualCase (t : Bool) :
    ((words.drop 1).take 4 = ["וליפקו", "נמי", "אתמוז", "וטבת"]) ∧
    (proposed1703 t true true = months1703 t + 2) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t a b : Bool) :
    ((words.drop 3).take 2 = ["אתמוז", "וטבת"]) ∧
    (proposed1703 t a b = months1703 t + 1 ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases b <;> decide

end Talmud.TheQuestionAboutTwoMoreFastMonths
